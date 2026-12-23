import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Shift
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Map
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetCell
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The picture is open below height `2/3`

Round the inside of a triangle the space is a chart made of the two tetrahedra there, and every
point of height under one lies inside some triangle or next to it. So by invariance of domain the
picture takes open sets below height `2/3` to open sets.

## Main results

* `Canon.ChainMail.height_eq_blockHeight`: the height in the coordinates of a tetrahedron;
* `Canon.ChainMail.exists_triangleChart`: the chart at a triangle;
* `Canon.ChainMail.isOpen_pictureMap_image`: the picture is open below height `2/3`.
-/

open Set
open scoped Topology

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The height read off the coordinates in a tetrahedron. -/
theorem height_eq_blockHeight [Nontrivial V] {t : T.Simplex 3} {x : Space T} {c : ℝ} (hc : c < 1)
    (ht : x ∈ tetPart T t) (hx : x ∈ lowSet T c) : height x = blockHeight (tetWeights T t x) := by
  have hw := tetWeights_mem ht hx
  have key : ∀ d < 1, height x ≤ d ↔ blockHeight (tetWeights T t x) ≤ d := fun d hd => by
    rw [blockHeight_le_iff hw.1, show height x = cutHeight 3 x.1 from rfl,
      ← mem_lowSet_iff_cutHeight hd, mem_lowSet_iff_of_simplex t ht]
    rfl
  have h₁ : height x ≤ c := (mem_lowSet_iff_cutHeight hc x).1 hx
  have h₂ : blockHeight (tetWeights T t x) ≤ c := (key c hc).1 h₁
  exact le_antisymm ((key _ (h₂.trans_lt hc)).2 le_rfl) ((key _ (h₁.trans_lt hc)).1 le_rfl)

/-- Round the inside of a triangle the space is a chart, the last coordinate telling on which side
of the triangle a point lies. -/
theorem exists_triangleChart (s : T.Simplex 2) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (ψ : EuclideanSpace ℝ (Fin 3) → Space T),
      IsOpen W ∧ ContinuousOn ψ W ∧ InjOn ψ W ∧ ψ '' W = {x | ∀ m, 0 < x.1 (s m)} := by
  obtain ⟨⟨t, i⟩, ⟨ht, ht₁⟩, htu⟩ := T.existsUnique_coface s 1
  obtain ⟨⟨t', j⟩, ⟨ht', ht₁'⟩, htu'⟩ := T.existsUnique_coface s (-1)
  set a := t i with ha_def
  set b := t' j with hb_def
  have hs : ∀ m, s m = t (i.succAbove m) := fun m => by rw [← ht]; rfl
  have hs' : ∀ m, s m = t' (j.succAbove m) := fun m => by rw [← ht']; rfl
  have ha : ∀ m, s m ≠ a := fun m e => Fin.succAbove_ne i m (t.injective ((hs m).symm.trans e))
  have hb : ∀ m, s m ≠ b := fun m e => Fin.succAbove_ne j m (t'.injective ((hs' m).symm.trans e))
  have hab : a ≠ b := fun e => by
    have hne : t ≠ t' := fun e' => by
      subst e'
      obtain rfl : i = j := t.injective e
      exact absurd (ht₁.symm.trans ht₁') (by decide)
    refine hne (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq ?_)
    have h₁ := Finset.insert_erase
      (show t i ∈ t.vertices from Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h₂ := Finset.insert_erase
      (show t' j ∈ t'.vertices from Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [← OrderedSimplicialComplex.Simplex.vertices_face, ← ha_def] at h₁
    rw [← OrderedSimplicialComplex.Simplex.vertices_face, ← hb_def] at h₂
    rw [← h₁, ← h₂, ht, ht', e]
  have h01 : s 0 ≠ s 1 := fun e => absurd (s.injective e) (by decide)
  have h02 : s 0 ≠ s 2 := fun e => absurd (s.injective e) (by decide)
  have h12 : s 1 ≠ s 2 := fun e => absurd (s.injective e) (by decide)
  let f : EuclideanSpace ℝ (Fin 3) → V → ℝ := fun v => Pi.single (s 0) (v 0) +
    Pi.single (s 1) (v 1) + Pi.single (s 2) (1 - v 0 - v 1 - |v 2|) +
    Pi.single a (max (v 2) 0) + Pi.single b (max (-v 2) 0)
  have f₀ : ∀ v, f v (s 0) = v 0 := fun v => by simp [f, h01, h02, ha 0, hb 0]
  have f₁ : ∀ v, f v (s 1) = v 1 := fun v => by simp [f, h01.symm, h12, ha 1, hb 1]
  have f₂ : ∀ v, f v (s 2) = 1 - v 0 - v 1 - |v 2| := fun v => by
    simp [f, h02.symm, h12.symm, ha 2, hb 2]
  have fa : ∀ v, f v a = max (v 2) 0 := fun v => by
    simp [f, (ha 0).symm, (ha 1).symm, (ha 2).symm, hab]
  have fb : ∀ v, f v b = max (-v 2) 0 := fun v => by
    simp [f, (hb 0).symm, (hb 1).symm, (hb 2).symm, hab.symm]
  have fz : ∀ v u, (∀ m, u ≠ s m) → u ≠ a → u ≠ b → f v u = 0 := fun v u h ha hb => by
    simp [f, h 0, h 1, h 2, ha, hb]
  set W := {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0 ∧ 0 < v 1 ∧ 0 < 1 - v 0 - v 1 - |v 2|}
  have hW : IsOpen W := by
    exact (isOpen_lt continuous_const (f := fun _ => (0 : ℝ))
      (g := fun v : EuclideanSpace ℝ (Fin 3) => v 0) (by fun_prop)).inter
      ((isOpen_lt continuous_const (f := fun _ => (0 : ℝ))
        (g := fun v : EuclideanSpace ℝ (Fin 3) => v 1) (by fun_prop)).inter
      (isOpen_lt continuous_const (f := fun _ => (0 : ℝ))
        (g := fun v : EuclideanSpace ℝ (Fin 3) => 1 - v 0 - v 1 - |v 2|) (by fun_prop)))
  have hmem : ∀ v ∈ W, f v ∈ geometricRealization T.toAbstractSimplicialComplex := by
    rintro v ⟨p₀, p₁, p₂⟩
    have hstd : f v ∈ stdSimplex ℝ V := by
      refine ⟨fun u => ?_, ?_⟩
      · have : ∀ (k : V) (c : ℝ), 0 ≤ c → 0 ≤ (Pi.single k c : V → ℝ) u :=
          fun k c hc => by rw [Pi.single_apply]; split_ifs <;> linarith
        simp only [f, Pi.add_apply]
        refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
          exact this _ _ (by first | linarith | exact le_max_right _ _)
      · simp only [f, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true]
        rcases le_total 0 (v 2) with h | h
        · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    rcases le_total 0 (v 2) with h | h
    · refine mem_iUnion₂.2 ⟨t.vertices, t.2.2, hstd, fun u hu => ?_⟩
      have e₁ : ∀ m, u ≠ s m := fun m e =>
        hu (e ▸ hs m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have e₂ : u ≠ a := fun e => hu (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rcases eq_or_ne u b with rfl | e₃
      · rw [fb, max_eq_right (by linarith)]
      · exact fz v u e₁ e₂ e₃
    · refine mem_iUnion₂.2 ⟨t'.vertices, t'.2.2, hstd, fun u hu => ?_⟩
      have e₁ : ∀ m, u ≠ s m := fun m e =>
        hu (e ▸ hs' m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have e₃ : u ≠ b := fun e => hu (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rcases eq_or_ne u a with rfl | e₂
      · rw [fa, max_eq_right h]
      · exact fz v u e₁ e₂ e₃
  have hv₀ : (!₂[1 / 3, 1 / 3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ W := by simp [W]; norm_num
  classical
  let ψ : EuclideanSpace ℝ (Fin 3) → Space T := fun v =>
    if h : v ∈ W then ⟨f v, hmem v h⟩ else ⟨f _, hmem _ hv₀⟩
  have hψ : ∀ v ∈ W, (ψ v).1 = f v := fun v h => by simp [ψ, h]
  refine ⟨W, ψ, hW, ?_, fun v hv w hw e => ?_, ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr ?_ hψ)
    have hc : Continuous f := by
      refine continuous_pi fun u => ?_
      simp only [f, Pi.add_apply, Pi.single_apply]
      split_ifs <;> fun_prop
    exact hc.continuousOn
  · have e' : f v = f w := (hψ v hv).symm.trans ((congrArg Subtype.val e).trans (hψ w hw))
    have ea := congrFun e' a
    have eb := congrFun e' b
    rw [fa, fa] at ea
    rw [fb, fb] at eb
    ext k
    fin_cases k
    · show v 0 = w 0
      rw [← f₀ v, ← f₀ w, e']
    · show v 1 = w 1
      rw [← f₁ v, ← f₁ w, e']
    · show v 2 = w 2
      rcases le_total 0 (v 2) with h | h <;> rcases le_total 0 (w 2) with h' | h' <;>
        simp [h, h'] at ea eb <;> linarith
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩ m
    rw [hψ v hv]
    obtain ⟨p₀, p₁, p₂⟩ := hv
    fin_cases m
    · exact (f₀ v).symm ▸ p₀
    · exact (f₁ v).symm ▸ p₁
    · exact (f₂ v).symm ▸ p₂
  obtain ⟨S, hS, hSu⟩ := exists_support x
  have hsub : s.vertices ⊆ S := fun u hu => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
    exact (hSu _).2 (hx m)
  have hother : ∀ u ∈ S, u ∉ s.vertices → u = a ∨ u = b := by
    intro u hu hus
    obtain ⟨t'', ht''⟩ := OrderedSimplicialComplex.exists_simplex (n := 3)
      ((T.isRelLowerSet_faces hS).2 (Finset.insert_subset hu hsub) (Finset.insert_nonempty _ _))
      (by rw [Finset.card_insert_of_notMem hus,
        OrderedSimplicialComplex.Simplex.card_vertices])
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1
      (show u ∈ t''.vertices from ht'' ▸ Finset.mem_insert_self _ _)
    have hf : t''.face k = s := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq <| by
      rw [OrderedSimplicialComplex.Simplex.vertices_face, hk, ht'', Finset.erase_insert hus]
    rcases Int.units_eq_one_or (T.inducedSign (t'', k)) with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (htu (t'', k) ⟨hf, e⟩)
      exact .inl hk.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (htu' (t'', k) ⟨hf, e⟩)
      exact .inr hk.symm
  have hnot : ∀ m, s m ∈ s.vertices := fun m => Finset.mem_image_of_mem _ (Finset.mem_univ m)
  have hzero : x.1 a = 0 ∨ x.1 b = 0 := by
    by_contra! hne
    have hpos : ∀ u, x.1 u ≠ 0 → u ∈ S := fun u h =>
      (hSu u).2 ((coord_nonneg x u).lt_of_ne' h)
    have h5 : (insert a (insert b s.vertices)).card ≤ S.card := Finset.card_le_card
      (Finset.insert_subset (hpos a hne.1) (Finset.insert_subset (hpos b hne.2) hsub))
    have a' : a ∉ s.vertices := fun h => by
      obtain ⟨m, -, hm⟩ := Finset.mem_image.1 h
      exact ha m hm
    have b' : b ∉ s.vertices := fun h => by
      obtain ⟨m, -, hm⟩ := Finset.mem_image.1 h
      exact hb m hm
    rw [Finset.card_insert_of_notMem (by simp [hab, a']), Finset.card_insert_of_notMem b',
      OrderedSimplicialComplex.Simplex.card_vertices] at h5
    have := T.isSingularManifold.card_le S hS
    omega
  set v : EuclideanSpace ℝ (Fin 3) := !₂[x.1 (s 0), x.1 (s 1), x.1 a - x.1 b] with hv
  have hv2 : |v 2| = x.1 a + x.1 b ∧ max (v 2) 0 = x.1 a ∧ max (-v 2) 0 = x.1 b := by
    have e : v 2 = x.1 a - x.1 b := by simp [hv]
    rw [e]
    rcases hzero with h | h <;> simp [h, coord_nonneg x, abs_of_nonneg]
  have hsum : x.1 (s 0) + x.1 (s 1) + x.1 (s 2) + x.1 a + x.1 b = 1 := by
    rw [← sum_coord x, ← Finset.sum_subset
      (Finset.subset_univ ({s 0, s 1, s 2, a, b} : Finset V))]
    · simp [h01, h02, h12, ha, hb, hab]
      ring
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      by_contra h
      rcases hother u ((hSu u).2 ((coord_nonneg x u).lt_of_ne' h)) (fun hm => by
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hm
        fin_cases m
        · exact hu.1 rfl
        · exact hu.2.1 rfl
        · exact hu.2.2.1 rfl) with e | e
      · exact hu.2.2.2.1 e
      · exact hu.2.2.2.2 e
  have h2 : 1 - v 0 - v 1 - |v 2| = x.1 (s 2) := by
    rw [hv2.1]; simp [hv]; linarith
  have hvW : v ∈ W := ⟨by simpa [hv] using hx 0, by simpa [hv] using hx 1, h2.symm ▸ hx 2⟩
  refine ⟨v, hvW, Subtype.ext (funext fun u => ?_)⟩
  rw [hψ v hvW]
  by_cases hu : ∃ m, u = s m
  · obtain ⟨m, rfl⟩ := hu
    fin_cases m
    · exact (f₀ v).trans (by simp [hv])
    · exact (f₁ v).trans (by simp [hv])
    · exact (f₂ v).trans h2
  push Not at hu
  rcases eq_or_ne u a with rfl | hua
  · rw [fa, hv2.2.1]
  rcases eq_or_ne u b with rfl | hub
  · rw [fb, hv2.2.2]
  rw [fz v u hu hua hub]
  by_contra h
  exact (hother u ((hSu u).2 ((coord_nonneg x u).lt_of_ne' (Ne.symm h))) fun hm => by
    obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
    exact hu m e.symm).elim hua hub

variable [Nontrivial V]

/-- **The picture takes open sets below height `2/3` to open sets.** -/
theorem isOpen_pictureMap_image {U : Set (lowSet T (2 / 3))} (hU : IsOpen U)
    (h : ∀ x ∈ U, height x.1 < 2 / 3) : IsOpen (pictureMap T '' U) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨S, -, hSu, hcard⟩ := exists_of_support x.1 (show (2 / 3 : ℝ) < 1 by norm_num) x.2
  obtain ⟨t, ht⟩ := exists_mem_tetPart x.1 (show (2 / 3 : ℝ) < 1 by norm_num) x.2
  obtain ⟨i, hi⟩ : ∃ i, ∀ m, 0 < x.1.1 (t (Fin.succAbove i m)) := by
    have hsub : S ⊆ t.vertices := fun u hu => by
      by_contra hn
      exact ((hSu u).1 hu).ne' (ht u hn)
    by_cases hall : ∀ k, 0 < x.1.1 (t k)
    · exact ⟨0, fun m => hall _⟩
    obtain ⟨i, hi⟩ := not_forall.1 hall
    refine ⟨i, fun m => (hSu _).1 ?_⟩
    have he : S ⊆ t.vertices.erase (t i) :=
      Finset.subset_erase.2 ⟨hsub, fun h => hi ((hSu _).1 h)⟩
    have hk : (t.vertices.erase (t i)).card ≤ S.card := by
      rw [Finset.card_erase_of_mem (show t i ∈ t.vertices from
        Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        OrderedSimplicialComplex.Simplex.card_vertices]
      omega
    rw [Finset.eq_of_subset_of_card_le he hk, Finset.mem_erase]
    exact ⟨fun e => Fin.succAbove_ne i m (t.injective e),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨W, ψ, hW, hψ, hψi, hψW⟩ := exists_triangleChart (t.face i)
  obtain ⟨v₀, hv₀, hψv₀⟩ : x.1 ∈ ψ '' W := hψW.symm ▸ hi
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  set D := W ∩ ψ ⁻¹' (O ∩ {y | height y < 2 / 3})
  have hD : IsOpen D := hψ.isOpen_inter_preimage hW
    (hO.inter (isOpen_lt continuous_height continuous_const))
  have hlow : ∀ v ∈ D, ψ v ∈ lowSet T (2 / 3) := fun v hv =>
    (mem_lowSet_iff_cutHeight (by norm_num) _).2 hv.2.2.le
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    if h : ψ v ∈ lowSet T (2 / 3) then pictureMap T ⟨ψ v, h⟩ else 0
  have hg : ∀ v (hv : v ∈ D), g v = pictureMap T ⟨ψ v, hlow v hv⟩ := fun v hv =>
    dif_pos (hlow v hv)
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_pictureMap.comp (((continuousOn_iff_continuous_domRestrict.1
      (hψ.mono inter_subset_left)).subtype_mk fun v => hlow v.1 v.2))).congr fun v => ?_
    exact (hg v.1 v.2).symm
  have hgi : InjOn g D := fun v hv w hw e => by
    rw [hg v hv, hg w hw] at e
    exact hψi hv.1 hw.1 (congrArg Subtype.val (pictureMap_injective e))
  refine Filter.mem_of_superset
    ((isOpen_image_of_continuousOn_injOn hD hgc hgi).mem_nhds ⟨v₀, ?_, ?_⟩) ?_
  · refine ⟨hv₀, ?_⟩
    rw [mem_preimage, hψv₀]
    exact ⟨show x ∈ Subtype.val ⁻¹' O from hOU.symm ▸ hx, h x hx⟩
  · have hv₀D : v₀ ∈ D := ⟨hv₀, by
      rw [mem_preimage, hψv₀]
      exact ⟨show x ∈ Subtype.val ⁻¹' O from hOU.symm ▸ hx, h x hx⟩⟩
    rw [hg v₀ hv₀D]
    exact congrArg (pictureMap T) (Subtype.ext hψv₀)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨ψ v, hlow v hv⟩, ?_, (hg v hv).symm⟩
    rw [← hOU]
    exact hv.2.1

end Canon.ChainMail

end
