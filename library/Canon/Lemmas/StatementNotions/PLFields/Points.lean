import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLFields.Operations
import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.Topology.MeagreReal

/-!
# Labelled points as fields

Finitely many labelled points in the interior of the manifolds of dimension `n` form a system of
fields.  The product of the labels in a commutative monoid does not change under an extended
isotopy, and gluing multiplies it.

## Main definitions

* `PLBlob.points n A`: the points labelled in `A`.
* `PLBlob.labelProd x`: the product of the labels.
* `PLBlob.evaluation K A X`: linear combinations of labelled points are evaluated in the algebra of
  labels.
-/

open Set Function

noncomputable section

namespace PLBlob

variable {k n : ℕ}

section Points

variable {A : Type} [One A]

/-- Finitely many points in the interior of the manifolds of dimension `n`, labelled by elements of
`A`, where a point with label `1` is omitted.  On a manifold of smaller dimension there is one
field, without points. -/
abbrev PointField (n : ℕ) (A : Type) [One A] (X : Manifold k) : Type :=
  {x : X → A // (mulSupport x).Finite ∧ Disjoint (mulSupport x) X.rim ∧ k ≤ n ∧ (k < n → x = 1)}

/-- The field without points. -/
def noPoints (A : Type) [One A] (X : Manifold k) (hk : k ≤ n) : PointField n A X :=
  ⟨1, by simp, by simp, hk, fun _ => rfl⟩

/-- The labels of the boundary points are `1`. -/
theorem apply_incl {X : Manifold (k + 1)} (x : PointField n A X) {p : X}
    (hp : p ∈ range X.incl) : x.1 p = 1 :=
  notMem_mulSupport.1 fun h => Set.disjoint_left.1 x.2.2.1 h hp

theorem eq_comp_incl {X : Manifold (k + 1)} (x : PointField n A X) :
    (noPoints A X.boundary ((Nat.le_succ k).trans x.2.2.2.1) : PointField n A _).1 =
      x.1 ∘ X.incl :=
  funext fun p => (apply_incl x (mem_range_self p)).symm

/-- The points of `x` are pulled back along `f`. -/
def pullPoints {X Y : Manifold k} (x : PointField n A X) (f : Y → X)
    (hf : InjOn f (f ⁻¹' mulSupport x.1)) (h : ∀ p ∈ Y.rim, x.1 (f p) = 1) :
    PointField n A Y :=
  ⟨x.1 ∘ f, by rw [mulSupport_comp_eq_preimage]; exact x.2.1.preimage hf,
    Set.disjoint_left.2 fun p hp hr => hp (h p hr), x.2.2.2.1, fun hk => by
      rw [x.2.2.2.2 hk]; rfl⟩

/-- Points off the seam of a gluing are points on the manifold before the gluing. -/
theorem exists_eq_comp_proj {X W : Manifold (k + 1)} (g : Gluing X W) {w : PointField n A W}
    {e : W.Homeo W} (h : ∀ p ∈ mulSupport w.1, e.symm p ∉ g.proj '' range X.incl) :
    ∃ x : PointField n A X, x.1 = w.1 ∘ e ∘ g.proj := by
  have hx {p : X} (hp : e (g.proj p) ∈ mulSupport w.1) : p ∉ range X.incl := fun hr =>
    h _ hp ⟨p, hr, (e.symm_apply_apply _).symm⟩
  exact ⟨pullPoints w (e ∘ g.proj) (fun p hp q _ hpq => g.eq_of_proj_eq (hx hp)
    (EquivLike.injective e hpq)) fun p hr => notMem_mulSupport.1 fun hp => hx hp hr, rfl⟩

/-- **Labelled points**: a field on a manifold of dimension `n` consists of finitely many labelled
points in the interior.  It splits along a cut if no point lies on the cut. -/
def points (n : ℕ) (A : Type) [One A] : SystemOfFields n where
  Field := PointField n A
  Restricts f x z := z.1 = x.1 ∘ f
  isEmpty_field X h := ⟨fun x => h.not_ge x.2.2.2.1⟩
  nonempty_field X h _ := ⟨noPoints A X h⟩
  restricts_id x := rfl
  restricts_unique h h' := Subtype.ext (h.trans h'.symm)
  restricts_comp {_ _ _ _ _ _ f g x z w} (h : z.1 = x.1 ∘ f) (h' : w.1 = z.1 ∘ g) :=
    show w.1 = (x.1 ∘ f) ∘ g by rw [h', h]
  restricts_of_comp {_ _ _ _ _ _ f g x z w} _ (h : z.1 = x.1 ∘ f) (h' : w.1 = x.1 ∘ (f ∘ g)) :=
    show w.1 = z.1 ∘ g by rw [h', h]; rfl
  restricts_of_range_eq _ h hx hx' hz :=
    hz.trans (eqOn_range.1 ((eqOn_range.2 (hx.symm.trans hx')).mono h.subset))
  exists_restricts_homeo e x := ⟨pullPoints x e (EquivLike.injective e).injOn fun p hr =>
    notMem_mulSupport.1 fun h =>
      Set.disjoint_left.1 x.2.2.1 h ((Manifold.mem_rim_homeo e).2 hr), rfl⟩
  exists_restricts_boundary x := ⟨_, eq_comp_incl x⟩
  exists_restricts_summand h z := ⟨pullPoints z _ h.injective_left.injOn fun p hr =>
    notMem_mulSupport.1 fun h' => Set.disjoint_left.1 z.2.2.1 h' (h.mem_rim_left.2 hr), rfl⟩
  exists_sum {k X Y Z i j} h x y := by
    have hi (p) : extend i x.1 (extend j y.1 1) (i p) = x.1 p := h.injective_left.extend_apply _ _ p
    have hj (p) : extend i x.1 (extend j y.1 1) (j p) = y.1 p := by
      rw [extend_apply' _ _ _ fun ⟨q, hq⟩ => Set.disjoint_left.1 h.isCompl_range.disjoint ⟨q, hq⟩
        ⟨p, rfl⟩]
      exact h.injective_right.extend_apply _ _ p
    have hs {p} (hp : p ∈ mulSupport (extend i x.1 (extend j y.1 1))) :
        p ∈ i '' mulSupport x.1 ∪ j '' mulSupport y.1 := by
      rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨q, fun h => hp ((hi q).trans h), rfl⟩
      · exact Or.inr ⟨q, fun h => hp ((hj q).trans h), rfl⟩
    refine ⟨⟨_, ((x.2.1.image i).union (y.2.1.image j)).subset fun p => hs, ?_, x.2.2.2.1,
      fun hk => ?_⟩, funext fun p => (hi p).symm, funext fun p => (hj p).symm⟩
    · refine Set.disjoint_left.2 fun p hp hr => ?_
      rcases hs hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Set.disjoint_left.1 x.2.2.1 hq (h.mem_rim_left.1 hr)
      · exact Set.disjoint_left.1 y.2.2.1 hq ((PLTopology.IsSum.symm h).mem_rim_left.1 hr)
    · refine mulSupport_eq_empty_iff.1 (eq_empty_of_forall_notMem fun p hp => ?_)
      rcases hs hp with ⟨q, hq, -⟩ | ⟨q, hq, -⟩
      · exact hq (congrFun (x.2.2.2.2 hk) q)
      · exact hq (congrFun (y.2.2.2.2 hk) q)
  restricts_sum {_ _ _ _ _ _ i j f w x y z} h (hx : x.1 = z.1 ∘ i) (hy : y.1 = z.1 ∘ j)
      (hfx : x.1 = w.1 ∘ (f ∘ i)) (hfy : y.1 = w.1 ∘ (f ∘ j)) := by
    refine funext fun p => ?_
    rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact congrFun (hx.symm.trans hfx) q
    · exact congrFun (hy.symm.trans hfy) q
  existsUnique_glue {k X W} g x _ _ _ := by
    let s := surjInv g.proj_surjective
    have hs (p : X) : x.1 (s (g.proj p)) = x.1 p := by
      rcases (g.proj_eq_iff _ _).1 (surjInv_eq g.proj_surjective (g.proj p)) with
        h | ⟨q, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · exact congrArg x.1 h
      all_goals
        exact (apply_incl x ⟨_, h.symm⟩).trans (apply_incl x ⟨_, h'.symm⟩).symm
    refine existsUnique_of_exists_of_unique ⟨⟨x.1 ∘ s, ?_, ?_, x.2.2.2.1,
      fun hk => by rw [x.2.2.2.2 hk]; rfl⟩, funext fun p => (hs p).symm⟩ fun w w' hw hw' =>
        Subtype.ext (g.proj_surjective.injective_comp_right (hw.symm.trans hw'))
    · rw [mulSupport_comp_eq_preimage]
      exact x.2.1.preimage (injective_surjInv g.proj_surjective).injOn
    · refine Set.disjoint_left.2 fun p hp hr => Set.disjoint_left.1 x.2.2.1 hp ?_
      exact g.mem_range_incl_of_proj ((surjInv_eq g.proj_surjective p).symm ▸ hr)
  exists_restricts_seam g w x h := ⟨noPoints A g.seam ((Nat.le_succ _).trans x.2.2.2.1),
    funext fun p => (apply_incl x (mem_range_self (g.fst p))).symm⟩
  restricts_glue g _ _ _ _ hw hv := g.proj_surjective.injective_comp_right (hw.symm.trans hv)
  restricts_boundary_glue g w w' _ _ _ _ _ _ _ _ hc :=
    hc.trans ((eq_comp_incl w).symm.trans (eq_comp_incl w'))
  exists_productField {k _ E π _} hk _ _ _ _ y :=
    ⟨noPoints A E hk, show 1 = y.1 ∘ π by rw [y.2.2.2.2 hk]; rfl⟩
  exists_splitting_near g w ε hε := by
    obtain ⟨e, -, hed, he⟩ := exists_isIsotopicToId_avoid g.dense_compl_image w.2.1 w.2.2.1 hε
    obtain ⟨x, hx⟩ := exists_eq_comp_proj g (e := e.symm) he
    refine ⟨e.symm, x, fun p => ?_, hx⟩
    have h := hed (e.symm p)
    rwa [e.apply_symm_apply, dist_comm] at h
  exists_isMeagre_restricts_sublevel {k X} h hh x := by
    refine ⟨h '' mulSupport x.1, (x.2.1.image h).isMeagre, fun t ht L i hi hinj hr =>
      ⟨pullPoints x i hinj.injOn fun l hlr => notMem_mulSupport.1 fun hl => ?_, rfl⟩⟩
    have hlt : h (i l) < t := lt_of_le_of_ne (hr ▸ mem_range_self l : i l ∈ {p | h p ≤ t})
      fun h' => ht ⟨i l, hl, h'⟩
    refine Set.disjoint_left.1 x.2.2.1 hl ((Manifold.mem_rim_iff hi.continuous hinj ?_).2 hlr)
    rw [hr]
    filter_upwards [(isOpen_lt hh.1 continuous_const).mem_nhds hlt] with p hp using le_of_lt hp
  exists_eqvGen_glue {k X W} g w _ _ _ _ _ _ := by
    obtain ⟨e, hei, -, he⟩ := exists_isIsotopicToId_avoid g.dense_compl_image w.2.1 w.2.2.1 one_pos
    let w' : PointField n A W := pullPoints w e.symm (EquivLike.injective e.symm).injOn
      fun p hr => notMem_mulSupport.1 fun h =>
        Set.disjoint_left.1 w.2.2.1 h ((Manifold.mem_rim_homeo e.symm).2 hr)
    have hw' : w.1 = (w.1 ∘ e.symm) ∘ e := funext fun p => by
      rw [comp_apply, comp_apply, e.symm_apply_apply]
    obtain ⟨x, hx⟩ := exists_eq_comp_proj g (w := w') (e := .refl _) fun p hp => by
      have h := he _ hp
      rwa [e.apply_symm_apply] at h
    exact ⟨w', x, hx, .rel _ _ (.inl ⟨e, hei, hw'⟩)⟩

end Points

section Product

variable {A : Type} [CommMonoid A]

/-- The product of the labels. -/
def labelProd {X : Manifold k} (x : (points n A).Field X) : A := ∏ᶠ p, x.1 p

theorem labelProd_eq {l : ℕ} {Z : Manifold l} {X : Manifold k} {f : Z → X}
    {x : (points n A).Field X} {z : (points n A).Field Z} (h : (points n A).Restricts f x z)
    (hf : InjOn f (mulSupport z.1)) (hr : mulSupport x.1 ⊆ range f) :
    labelProd x = labelProd z := by
  rw [labelProd, labelProd, ← finprod_mem_mulSupport x.1, ← finprod_mem_mulSupport z.1]
  refine (finprod_mem_eq_of_bijOn f ⟨fun p hp => ?_, hf, fun q hq => ?_⟩
    fun p _ => congrFun h p).symm
  · exact fun h' => hp ((congrFun h p).trans h')
  · obtain ⟨p, rfl⟩ := hr hq
    exact ⟨p, fun h' => hq ((congrFun h p).symm.trans h'), rfl⟩

/-- The product of the labels does not change under an extended isotopy. -/
theorem ExtendedIsotopic.labelProd_congr {M : Manifold (k + 1)} {x x' : (points n A).Field M}
    (h : ExtendedIsotopic (points n A) x x') : labelProd x = labelProd x' := by
  induction h with
  | rel x x' h =>
    obtain ⟨e, -, he⟩ | ⟨C, y, z, -, hz, hl, hr⟩ := h
    · exact (labelProd_eq he (EquivLike.injective e).injOn
        ((EquivLike.surjective e).range_eq ▸ subset_univ _)).symm
    · refine (labelProd_eq hl (fun p hp q _ hpq => ?_) fun q hq => ?_).symm
      · have hp' : C.inl p ∉ range C.sum.incl := fun h =>
          Set.disjoint_left.1 x.2.2.1 hp (C.isSum.mem_rim_left.1 h)
        exact C.isSum.injective_left (C.glue.eq_of_proj_eq hp' hpq)
      · obtain ⟨q, rfl⟩ := C.glue.proj_surjective q
        rcases PLTopology.IsSum.exists_left_or_right C.isSum q with ⟨m, rfl⟩ | ⟨e, rfl⟩
        · exact mem_range_self m
        · refine (hq ((congrFun hr e).symm.trans ((congrFun hz e).trans ?_))).elim
          exact congrFun (y.2.2.2.2 x.2.2.2.1) _
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Extended isotopic fields with the same boundary value have the same product of labels. -/
theorem labelProd_eq_of_extendedIsotopic {M : Manifold (k + 1)} {b : (points n A).Field M.boundary}
    {x x' : (points n A).Field M} (h : ((points n A).bd x = b ∧ (points n A).bd x' = b) ∧
      ExtendedIsotopic (points n A) x x') : labelProd x = labelProd x' :=
  h.2.labelProd_congr

/-- **Gluing multiplies the labels**. -/
theorem labelProd_glue {P R Z B : Manifold (n + 1)} {i : P → Z} {j : R → Z}
    (h : GluingSequence Z B) (hij : Manifold.IsSum i j) {x : (points (n + 1) A).Field B}
    {p : (points (n + 1) A).Field P} {r : (points (n + 1) A).Field R}
    (hp : (points (n + 1) A).Restricts (h.proj ∘ i) x p)
    (hr : (points (n + 1) A).Restricts (h.proj ∘ j) x r) :
    labelProd x = labelProd p * labelProd r := by
  obtain ⟨z, hi, hj⟩ := (points (n + 1) A).exists_sum hij p r
  have hz := (points (n + 1) A).restricts_sum hij hi hj hp hr
  have hu : range i ∪ range j = univ := hij.isCompl_range.sup_eq_top
  rw [labelProd_eq hz (fun a ha b _ hab => h.eq_of_proj_eq (Set.disjoint_left.1 z.2.2.1 ha) hab)
    (h.proj_surjective.range_eq ▸ subset_univ _), labelProd, ← finprod_mem_univ, ← hu]
  refine (finprod_mem_union' hij.isCompl_range.disjoint (z.2.1.inter_of_right _)
    (z.2.1.inter_of_right _)).trans ?_
  rw [finprod_mem_range hij.injective_left, finprod_mem_range hij.injective_right]
  exact congrArg₂ _ (finprod_congr fun q => (congrFun hi q).symm)
    (finprod_congr fun q => (congrFun hj q).symm)

/-- Every element is the product of the labels of a field on a ball. -/
theorem exists_labelProd_eq {B : Manifold (n + 1)} (hB : B.IsBall) (a : A) :
    ∃ x : (points (n + 1) A).Field B, labelProd x = a := by
  classical
  have : Nonempty B := hB.some.symm.toHomeomorph.toEquiv.nonempty_congr.1 ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨p, hp⟩ := B.dense_compl_rim.nonempty
  refine ⟨⟨Pi.mulSingle p a, (finite_singleton p).subset Pi.mulSupport_mulSingle_subset,
    (Set.disjoint_singleton_left.2 hp).mono_left Pi.mulSupport_mulSingle_subset, le_rfl,
    fun h => (lt_irrefl _ h).elim⟩, ?_⟩
  exact (finprod_eq_single _ p fun q hq => Pi.mulSingle_eq_of_ne (M := fun _ => A) hq a).trans
    (Pi.mulSingle_eq_same (M := fun _ => A) p a)

end Product

section Evaluation

universe w

variable (K : Type w) [CommRing K] (A : Type) [CommRing A] [Algebra K A]

/-- The evaluation of combinations of labelled points in the algebra of labels. -/
def evaluation (X : Manifold k) : ((points n A).Field X →₀ K) →ₗ[K] A :=
  Finsupp.linearCombination K labelProd

variable {K A}

theorem evaluation_single {X : Manifold k} (x : (points n A).Field X) :
    evaluation K A X (Finsupp.single x 1) = labelProd x := by
  rw [evaluation, Finsupp.linearCombination_single, one_smul]

/-- Homeomorphisms do not change the evaluation. -/
theorem evaluation_map {X Y : Manifold k} (e : X.Homeo Y) (u : (points n A).Field X →₀ K) :
    evaluation K A Y (u.mapDomain ((points n A).map e)) = evaluation K A X u := by
  rw [evaluation, Finsupp.linearCombination_mapDomain]
  exact congrArg (Finsupp.linearCombination K · u) (funext fun x =>
    labelProd_eq ((points n A).restricts_map e x) (EquivLike.injective e).injOn
      ((EquivLike.surjective e).range_eq ▸ subset_univ _))

theorem evaluation_surjective {B : Manifold (n + 1)} (hB : B.IsBall) :
    Surjective (evaluation (n := n + 1) K A B) := fun a =>
  let ⟨x, hx⟩ := exists_labelProd_eq hB a
  ⟨Finsupp.single x 1, (evaluation_single x).trans hx⟩

end Evaluation

end PLBlob

end
