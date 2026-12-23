/-
The permissible decompositions of the unit interval and the tensor product over an A∞ category.
-/
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Functoriality
import Canon.StatementNotions.AInfinityTensorProduct

/-!
# The permissible decompositions of the unit interval

The tensor product of two modules over a disk-like A∞ `1`-category is the homotopy colimit over the
permissible decompositions of an interval with two marked ends.  These are given by their cuts.

## Main definitions

* `PLBlob.MarkedDecomposition`: the permissible decompositions, ordered by refinement.

## Main results

* `PLBlob.AInfinityCategory.exists_iso_hocolim_decompositions`: the diagram on the finite sets of
  cuts is one on the permissible decompositions, with the tensor product as homotopy colimit.
-/

open Set

namespace PLBlob

/-- Two numbers of a finite set are **neighbours** in it if no other number of the set lies between
them. -/
def IsNeighbours (E : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ E ∧ b ∈ E ∧ a < b ∧ ∀ c ∈ E, c ≤ a ∨ b ≤ c

section Neighbours

variable {E : Finset ℝ} {a b a' b' p : ℝ}

theorem exists_isNeighbours (ha : a ∈ E) (hb : b ∈ E) (hap : a ≤ p) (hpb : p < b) :
    ∃ a' b', IsNeighbours E a' b' ∧ p ∈ Ico a' b' ∧ Icc a' b' ⊆ Icc a b := by
  obtain ⟨a', ha', h1⟩ := (E.filter (· ≤ p)).exists_max_image id ⟨a, by simp [ha, hap]⟩
  obtain ⟨b', hb', h2⟩ := (E.filter (p < ·)).exists_min_image id ⟨b, by simp [hb, hpb]⟩
  simp only [Finset.mem_filter, id] at *
  exact ⟨a', b', ⟨ha'.1, hb'.1, ha'.2.trans_lt hb'.2, fun c hc => (le_or_gt c p).imp
    (fun h => h1 c ⟨hc, h⟩) fun h => h2 c ⟨hc, h⟩⟩, ⟨ha'.2, hb'.2⟩,
      Icc_subset_Icc (h1 a ⟨ha, hap⟩) (h2 b ⟨hb, hpb⟩)⟩

theorem IsNeighbours.eq (h : IsNeighbours E a b) (h' : IsNeighbours E a' b') (h1 : a < b')
    (h2 : a' < b) : a = a' ∧ b = b' :=
  ⟨le_antisymm ((h'.2.2.2 a h.1).resolve_right h1.not_ge)
    ((h.2.2.2 a' h'.1).resolve_right h2.not_ge),
    le_antisymm ((h.2.2.2 b' h'.2.1).resolve_left h1.not_ge)
      ((h'.2.2.2 b h.2.1).resolve_left h2.not_ge)⟩

open scoped Classical in
/-- The intervals between neighbours. -/
noncomputable def intervals (E : Finset ℝ) : Finset (Set ℝ) :=
  ((E ×ˢ E).filter fun p => IsNeighbours E p.1 p.2).image fun p => Icc p.1 p.2

theorem mem_intervals {J : Set ℝ} : J ∈ intervals E ↔ ∃ a b, IsNeighbours E a b ∧ Icc a b = J := by
  simp only [intervals, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, h, e⟩ => ⟨a, b, h.2, e⟩, fun ⟨a, b, h, e⟩ => ⟨a, b, ⟨⟨h.1, h.2.1⟩, h⟩, e⟩⟩

/-- An interval between two numbers of the set is the union of the intervals between neighbours that
lie in it. -/
theorem sUnion_intervals (ha : a ∈ E) (hb : b ∈ E) (hab : a < b) :
    ⋃₀ {J ∈ (intervals E : Set (Set ℝ)) | J ⊆ Icc a b} = Icc a b := by
  refine (sUnion_subset fun J hJ => hJ.2).antisymm ((closure_Ico hab.ne).symm.subset.trans
    (closure_minimal (fun p hp => ?_) (sUnion_eq_biUnion ▸ ((intervals E).finite_toSet.subset
      (sep_subset _ _)).isClosed_biUnion fun J hJ => ?_)))
  · obtain ⟨a', b', h', hp', hs⟩ := exists_isNeighbours ha hb hp.1 hp.2
    exact ⟨_, ⟨mem_intervals.2 ⟨a', b', h', rfl⟩, hs⟩, Ico_subset_Icc_self hp'⟩
  · obtain ⟨a, b, -, rfl⟩ := mem_intervals.1 hJ.1
    exact isClosed_Icc

end Neighbours

/-- A **permissible decomposition** of the unit interval with two marked ends: finitely many
intervals that cover it, of which two have at most one point in common and none has two marked
ends. -/
@[ext]
structure MarkedDecomposition where
  /-- The intervals of the decomposition. -/
  pieces : Finset (Set ℝ)
  isInterval : ∀ J ∈ pieces, ∃ a b, a < b ∧ Icc a b = J
  sUnion_eq : ⋃₀ (pieces : Set (Set ℝ)) = Icc 0 1
  subsingleton_inter : ∀ J ∈ pieces, ∀ K ∈ pieces, J ≠ K → (J ∩ K).Subsingleton
  notMem : ∀ J ∈ pieces, (0 : ℝ) ∈ J → (1 : ℝ) ∉ J

namespace MarkedDecomposition

/-- A decomposition **refines** another one if every piece of that one is a union of its pieces. -/
instance : Preorder MarkedDecomposition where
  le D D' := ∀ K ∈ D'.pieces, ∃ S ⊆ (D.pieces : Set (Set ℝ)), ⋃₀ S = K
  le_refl D K hK := ⟨{K}, singleton_subset_iff.2 hK, sUnion_singleton K⟩
  le_trans D D' D'' h h' K hK := by
    obtain ⟨S, hS, rfl⟩ := h' K hK
    choose! T hT hT' using h
    refine ⟨⋃ J ∈ S, T J, iUnion₂_subset fun J hJ => hT J (hS hJ), ?_⟩
    simp only [sUnion_iUnion]
    exact (iUnion₂_congr fun J hJ => hT' J (hS hJ)).trans sUnion_eq_biUnion.symm

/-- The ends of the pieces. -/
noncomputable def ends (x : Finset (Ioo (0 : ℝ) 1)) : Finset ℝ :=
  insert 0 (insert 1 (x.map (Function.Embedding.subtype _)))

variable {x y : Finset (Ioo (0 : ℝ) 1)}

theorem mem_ends {t : Ioo (0 : ℝ) 1} : (t : ℝ) ∈ ends x ↔ t ∈ x := by
  simp [ends, t.2.1, t.2.2, t.2.1.ne', t.2.2.ne]

theorem ends_subset_Icc {c : ℝ} (h : c ∈ ends x) : c ∈ Icc (0 : ℝ) 1 := by
  simp only [ends, Finset.mem_insert, Finset.mem_map] at h
  obtain rfl | rfl | ⟨t, -, rfl⟩ := h
  exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self t.2]

theorem zero_mem_ends : (0 : ℝ) ∈ ends x := Finset.mem_insert_self _ _

theorem one_mem_ends : (1 : ℝ) ∈ ends x := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- The decomposition with given cuts. -/
noncomputable def ofCuts (x : Finset (Ioo (0 : ℝ) 1)) (hx : x.Nonempty) : MarkedDecomposition where
  pieces := intervals (ends x)
  isInterval J hJ := by
    obtain ⟨a, b, h, e⟩ := mem_intervals.1 hJ
    exact ⟨a, b, h.2.2.1, e⟩
  sUnion_eq := by
    rw [← sUnion_intervals zero_mem_ends one_mem_ends zero_lt_one]
    congr 1
    refine (sep_eq_self_iff_mem_true.2 fun J hJ => ?_).symm
    obtain ⟨a, b, h, rfl⟩ := mem_intervals.1 hJ
    exact Icc_subset_Icc (ends_subset_Icc h.1).1 (ends_subset_Icc h.2.1).2
  subsingleton_inter J hJ K hK hne := by
    obtain ⟨a, b, h, rfl⟩ := mem_intervals.1 hJ
    obtain ⟨a', b', h', rfl⟩ := mem_intervals.1 hK
    by_contra hs
    obtain ⟨p, hp, q, hq, hpq⟩ := (not_subsingleton_iff.1 hs).exists_lt
    obtain ⟨rfl, rfl⟩ := h.eq h' ((hp.1.1.trans_lt hpq).trans_le hq.2.2)
      ((hp.2.1.trans_lt hpq).trans_le hq.1.2)
    exact hne rfl
  notMem J hJ h0 h1 := by
    obtain ⟨a, b, h, rfl⟩ := mem_intervals.1 hJ
    obtain ⟨t, ht⟩ := hx
    exact (h.2.2.2 t (mem_ends.2 ht)).elim (fun h => (h.trans h0.1).not_gt t.2.1)
      fun h => (h1.2.trans h).not_gt t.2.2

theorem mem_iff_isLeast {hx : x.Nonempty} {t : Ioo (0 : ℝ) 1} :
    t ∈ x ↔ ∃ J ∈ (ofCuts x hx).pieces, IsLeast J (t : ℝ) := by
  constructor
  · intro h
    obtain ⟨a, b, h', ht, -⟩ :=
      exists_isNeighbours (mem_ends.2 h) (one_mem_ends (x := x)) le_rfl t.2.2
    obtain rfl : a = t := ht.1.antisymm ((h'.2.2.2 t (mem_ends.2 h)).resolve_right ht.2.not_ge)
    exact ⟨_, mem_intervals.2 ⟨_, b, h', rfl⟩, isLeast_Icc h'.2.2.1.le⟩
  · rintro ⟨J, hJ, h⟩
    obtain ⟨a, b, h', rfl⟩ := mem_intervals.1 hJ
    obtain rfl := h.unique (isLeast_Icc h'.2.2.1.le)
    exact mem_ends.1 h'.1

theorem ofCuts_le_iff {hx : x.Nonempty} {hy : y.Nonempty} : ofCuts x hx ≤ ofCuts y hy ↔ y ⊆ x := by
  refine ⟨fun h t ht => ?_, fun h K hK => ?_⟩
  · obtain ⟨K, hK, hK'⟩ := (mem_iff_isLeast (hx := hy)).1 ht
    obtain ⟨S, hS, rfl⟩ := h K hK
    obtain ⟨J, hJ, hJ'⟩ := hK'.1
    exact (mem_iff_isLeast (hx := hx)).2 ⟨J, hS hJ, hJ', fun p hp => hK'.2 ⟨J, hJ, hp⟩⟩
  · obtain ⟨a, b, h', rfl⟩ := mem_intervals.1 hK
    have hs : ends y ⊆ ends x := Finset.insert_subset_insert _ (Finset.insert_subset_insert _
      (Finset.map_subset_map.2 h))
    exact ⟨_, sep_subset _ _, sUnion_intervals (hs h'.1) (hs h'.2.1) h'.2.2.1⟩

/-- Every permissible decomposition is given by its cuts. -/
theorem exists_eq_ofCuts (D : MarkedDecomposition) : ∃ x hx, ofCuts x hx = D := by
  have hfin : {t : Ioo (0 : ℝ) 1 | ∃ J ∈ D.pieces, IsLeast J (t : ℝ)}.Finite := by
    refine (D.pieces.finite_toSet.biUnion (t := fun J => {t : Ioo (0 : ℝ) 1 | IsLeast J (t : ℝ)})
      fun J _ => Subsingleton.finite fun t ht t' ht' => Subtype.ext (ht.unique ht')).subset ?_
    rintro t ⟨J, hJ, ht⟩
    exact mem_biUnion hJ ht
  let x := hfin.toFinset
  have hx {a b} (h : a < b) (hJ : Icc a b ∈ D.pieces) (ha0 : 0 < a) (ha1 : a < 1) : a ∈ ends x :=
    mem_ends (t := ⟨a, ha0, ha1⟩) |>.2 (hfin.mem_toFinset.2 ⟨_, hJ, isLeast_Icc h.le⟩)
  have hsub {J} (hJ : J ∈ D.pieces) : J ⊆ Icc 0 1 := D.sUnion_eq ▸ subset_sUnion_of_mem hJ
  have heq {J K} (hJ : J ∈ D.pieces) (hK : K ∈ D.pieces) {p q : ℝ} (hp : p ∈ J ∩ K)
      (hq : q ∈ J ∩ K) (h : p < q) : J = K :=
    by_contra fun hne => h.ne (D.subsingleton_inter J hJ K hK hne hp hq)
  have key {a b} (h : a < b) (hJ : Icc a b ∈ D.pieces) : IsNeighbours (ends x) a b := by
    have ha := hsub hJ (left_mem_Icc.2 h.le)
    have hb := hsub hJ (right_mem_Icc.2 h.le)
    refine ⟨?_, ?_, h, fun c hc => ?_⟩
    · obtain rfl | ha0 := ha.1.eq_or_lt
      exacts [zero_mem_ends, hx h hJ ha0 (h.trans_le hb.2)]
    · obtain rfl | hb1 := hb.2.eq_or_lt
      · exact one_mem_ends
      -- the piece on the other side of `b`
      have hC : IsClosed (⋃₀ {K ∈ (D.pieces : Set (Set ℝ)) | b ∉ K}) := by
        rw [sUnion_eq_biUnion]
        refine (D.pieces.finite_toSet.subset (sep_subset _ _)).isClosed_biUnion fun K hK => ?_
        obtain ⟨c, d, -, rfl⟩ := D.isInterval K hK.1
        exact isClosed_Icc
      obtain ⟨p, hp, hbp⟩ := Filter.nonempty_of_mem (Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds fun ⟨K, hK, hb⟩ => hK.2 hb))
          (Ioo_mem_nhdsGT hb1))
      obtain ⟨K, hK, hpK⟩ := D.sUnion_eq.symm.subset ⟨hb.1.trans hbp.1.le, hbp.2.le⟩
      have hbK : b ∈ K := by_contra fun h => hp ⟨K, ⟨hK, h⟩, hpK⟩
      obtain ⟨c, d, hcd, rfl⟩ := D.isInterval K hK
      obtain rfl | hcb := hbK.1.eq_or_lt
      · exact hx hcd hK (ha.1.trans_lt h) hb1
      · have := heq hJ hK ⟨⟨le_max_left a c, (max_lt h hcb).le⟩, le_max_right a c,
          (max_lt h hcb).le.trans hbK.2⟩ ⟨right_mem_Icc.2 h.le, hbK⟩ (max_lt h hcb)
        exact (hbp.1.not_ge (this ▸ hpK).2).elim
    · by_contra! hc'
      obtain ⟨K, hK, hcK⟩ := hfin.mem_toFinset.1 (mem_ends
        (t := ⟨c, ha.1.trans_lt hc'.1, hc'.2.trans_le hb.2⟩) |>.1 hc)
      obtain ⟨c', d, hcd, rfl⟩ := D.isInterval K hK
      obtain rfl := hcK.unique (isLeast_Icc hcd.le)
      have := heq hJ hK ⟨⟨hc'.1.le, hc'.2.le⟩, left_mem_Icc.2 hcd.le⟩
        ⟨⟨(hc'.1.trans (lt_min hc'.2 hcd)).le, min_le_left b d⟩, (lt_min hc'.2 hcd).le,
          min_le_right b d⟩ (lt_min hc'.2 hcd)
      exact hc'.1.not_ge (this ▸ left_mem_Icc.2 h.le : a ∈ Icc c d).1
  have hne : x.Nonempty := by
    obtain ⟨J, hJ, hJ0⟩ := D.sUnion_eq.symm.subset (left_mem_Icc.2 zero_le_one)
    obtain ⟨a, b, h, rfl⟩ := D.isInterval J hJ
    obtain ⟨ha, hb, -⟩ := key h hJ
    have h0 := (ends_subset_Icc ha).1
    by_contra hx
    rw [Finset.not_nonempty_iff_eq_empty.1 hx] at ha hb
    simp only [ends, Finset.map_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
    obtain rfl | rfl := hb
    · exact (h.not_ge h0).elim
    obtain rfl | rfl := ha
    exacts [D.notMem _ hJ hJ0 (right_mem_Icc.2 zero_le_one), h.false]
  refine ⟨x, hne, MarkedDecomposition.ext (Finset.ext fun J => ⟨fun hJ => ?_, fun hJ => ?_⟩)⟩
  · obtain ⟨a, b, h, rfl⟩ := mem_intervals.1 hJ
    obtain ⟨K, hK, hpK⟩ := D.sUnion_eq.symm.subset (Icc_subset_Icc (ends_subset_Icc h.1).1
      (ends_subset_Icc h.2.1).2
        ⟨(left_lt_add_div_two.2 h.2.2.1).le, (add_div_two_lt_right.2 h.2.2.1).le⟩)
    obtain ⟨c, d, hcd, rfl⟩ := D.isInterval K hK
    obtain ⟨rfl, rfl⟩ := h.eq (key hcd hK) ((left_lt_add_div_two.2 h.2.2.1).trans_le hpK.2)
      (hpK.1.trans_lt (add_div_two_lt_right.2 h.2.2.1))
    exact hK
  · obtain ⟨a, b, h, rfl⟩ := D.isInterval J hJ
    exact mem_intervals.2 ⟨a, b, key h hJ, rfl⟩

end MarkedDecomposition

namespace AInfinityCategory

open CategoryTheory ChainFactorization FurtherNotions.HomotopyColimit

universe w

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
  (N : A.LeftModule left)

section Indices

variable {P P' : Type} [Preorder P] [Preorder P'] (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ)

/-- The maps of a diagram along a map of the indices that makes none of them smaller. -/
def alongMap (f : P →o P) (hf : ∀ x, x ≤ f x) : F ⟶ f.monotone.functor ⋙ F where
  app x := F.map (homOfLE (hf x))
  naturality _ _ g :=
    (F.map_comp g _).symm.trans (F.map_comp (homOfLE _) (f.monotone.functor.map g))

theorem hocolimMap_alongMap {f : P →o P} (hf : ∀ x, f x = x) :
    hocolimMap f (alongMap F f fun x => (hf x).ge) = 𝟙 _ := by
  refine (hocolimMap_congr (α' := 𝟙 F) (OrderHom.ext _ _ (funext hf)) fun x => ?_).trans
    (hocolimMap_id _ fun _ => rfl)
  exact (congrArg (· ≫ _) (eqToHom_map F (hf x).symm)).trans (eqToHom_trans _ _)

/-- The homotopy colimit depends on the indices only up to isomorphisms of ordered sets. -/
noncomputable def hocolimIso (e : P' ≃o P) : hocolim F ≅ hocolim (e.monotone.functor ⋙ F) where
  hom := hocolimMap (e.symm : P →o P') (alongMap F ((e : P' →o P).comp e.symm) fun x =>
    (e.apply_symm_apply x).ge)
  inv := hocolimMap (e : P' →o P) (𝟙 _)
  hom_inv_id := (hocolimMap_comp (e.symm : P →o P') _ (e : P' →o P) (𝟙 _) _ fun _ =>
    (Category.comp_id _).symm).symm.trans (hocolimMap_alongMap F e.apply_symm_apply)
  inv_hom_id := (hocolimMap_comp (e : P' →o P) (𝟙 _) (e.symm : P →o P') _ _ fun _ =>
    (Category.id_comp _).symm).symm.trans (hocolimMap_alongMap _ e.symm_apply_apply)

end Indices

/-- **The tensor product is the homotopy colimit over the permissible decompositions** of the unit
interval with two marked ends: these, ordered by refinement, are given by their cuts, the points at
which pieces begin. -/
theorem exists_iso_hocolim_decompositions :
    ∃ e : MarkedDecomposition ≃o {x : Finset (Ioo (0 : ℝ) 1) // x.Nonempty}ᵒᵈ,
      (∀ D t, t ∈ (e D).ofDual.1 ↔ ∃ J ∈ D.pieces, IsLeast J (t : ℝ)) ∧
        Nonempty (tensorProduct M N ≅
          hocolim (e.monotone.functor ⋙ decompositionDiagram M N)) := by
  let f : {x : Finset (Ioo (0 : ℝ) 1) // x.Nonempty}ᵒᵈ ↪o MarkedDecomposition :=
    OrderEmbedding.ofMapLEIff (fun x => .ofCuts x.ofDual.1 x.ofDual.2) fun _ _ =>
      MarkedDecomposition.ofCuts_le_iff
  let e : {x : Finset (Ioo (0 : ℝ) 1) // x.Nonempty}ᵒᵈ ≃o MarkedDecomposition :=
    RelIso.ofSurjective f fun D => by
      obtain ⟨x, hx, rfl⟩ := D.exists_eq_ofCuts
      exact ⟨.toDual ⟨x, hx⟩, rfl⟩
  have he x hx : e (.toDual ⟨x, hx⟩) = .ofCuts x hx := rfl
  refine ⟨e.symm, fun D t => ?_, ⟨hocolimIso _ e.symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := D.exists_eq_ofCuts
  rw [← he, e.symm_apply_apply, he]
  exact MarkedDecomposition.mem_iff_isLeast

end AInfinityCategory

end PLBlob
