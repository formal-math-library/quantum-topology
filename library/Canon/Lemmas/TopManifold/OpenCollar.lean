/-
Open collars on the outside of a manifold with boundary.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.Double

/-!
# Open collars on the outside of a manifold with boundary

A manifold with boundary to whose boundary an open collar is attached has no boundary.  So by
invariance of domain a manifold with boundary inside a manifold of the same dimension is open there
together with a collar of its boundary that lies outside it.

## Main results

* `TopManifold.exists_chart_attachCollar`: the manifold with the collar has charts in `ℝⁿ`.
* `TopManifold.exists_isOpen_inter_eq_union_collar`: it is open in a manifold of its dimension.
-/

open Set Topology Function

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A manifold with boundary to whose boundary an open collar is attached has no boundary. -/
theorem exists_chart_attachCollar
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source)
    (p : {p : X × EuclideanHalfSpace 1 // p.2.1 0 = 0 ∨ p.1 ∈ boundary n X}) :
    ∃ Ψ : OpenPartialHomeomorph {p : X × EuclideanHalfSpace 1 // p.2.1 0 = 0 ∨ p.1 ∈ boundary n X}
      (EuclideanSpace ℝ (Fin n)), p ∈ Ψ.source := by
  let T := {p : X × EuclideanHalfSpace 1 // p.2.1 0 = 0 ∨ p.1 ∈ boundary n X}
  let o : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  have ho (t : EuclideanHalfSpace 1) (ht : t.1 0 = 0) : t = o := by
    ext i
    rw [Subsingleton.elim i 0, ht]
    rfl
  -- the manifold
  let e : X ≃ₜ {p : T | p.1.2.1 0 = 0} :=
    { toFun := fun x => ⟨⟨(x, o), .inl rfl⟩, rfl⟩
      invFun := fun p => p.1.1.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (ho _ p.2).symm))
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val) }
  -- the collar
  let e' : boundary n X × EuclideanHalfSpace 1 ≃ₜ {p : T | p.1.1 ∈ boundary n X} :=
    { toFun := fun x => ⟨⟨(x.1, x.2), .inr x.1.2⟩, x.1.2⟩
      invFun := fun p => (⟨p.1.1.1, p.2⟩, p.1.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have h : Continuous fun p : {p : T | p.1.1 ∈ boundary n X} => p.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        exact (Continuous.subtype_mk (continuous_fst.comp h) _).prodMk (continuous_snd.comp h) }
  have hc (x : boundary n X × EuclideanHalfSpace 1) :
      (∃ Φ : OpenPartialHomeomorph (boundary n X × EuclideanHalfSpace 1) (EuclideanHalfSpace n),
        x ∈ Φ.source) ∧ (x ∈ boundary n (boundary n X × EuclideanHalfSpace 1) ↔ x.2.1 0 = 0) := by
    obtain ⟨m, rfl, Ψ, hΨ⟩ : ∃ (m : ℕ) (_ : n = 1 + m),
        ∃ Ψ : OpenPartialHomeomorph (boundary n X) (EuclideanSpace ℝ (Fin m)), x.1 ∈ Ψ.source := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      exact ⟨m, add_comm m 1, exists_chart_boundary x.1⟩
    refine ⟨⟨((Homeomorph.prodComm _ _).transOpenPartialHomeomorph
      ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod Ψ)).trans
        (halfSpaceAppend 1 m).toOpenPartialHomeomorph, by simp [hΨ]⟩, ?_⟩
    rw [mem_boundary_prod_iff' ⟨Ψ, hΨ⟩ ⟨.refl _, mem_univ _⟩, boundary_halfSpace]
    rfl
  refine exists_chart_of_isClosed_union (A := {p : T | p.1.2.1 0 = 0})
    (B := {p : T | p.1.1 ∈ boundary n X})
    (isClosed_eq (by fun_prop) continuous_const)
    ((isClosed_boundary_of_forall_exists_chart hX).preimage (by fun_prop))
    (eq_univ_of_forall fun p => p.2) (fun a => ?_) (fun b => ?_) ?_ ?_ p
  · obtain ⟨Φ, hΦ⟩ := hX (e.symm a)
    exact ⟨e.symm.transOpenPartialHomeomorph Φ, hΦ⟩
  · obtain ⟨Φ, hΦ⟩ := (hc (e'.symm b)).1
    exact ⟨e'.symm.transOpenPartialHomeomorph Φ, hΦ⟩
  · rw [← preimage_boundary e.symm]
    rfl
  · rw [← preimage_boundary e'.symm]
    ext b
    exact (hc _).2

/-- **An outer collar makes a manifold with boundary open.**  Let `B` be a subspace of `X` locally
homeomorphic to `ℝⁿ`, let the `n`-manifold with boundary `Q` lie in `B`, and let `f` map the product
of the boundary of `Q` with an interval injectively to `B`, so that it starts at the boundary and
meets `Q` there only.  Then `Q` and the collar without its outer end are open in `B` together. -/
theorem exists_isOpen_inter_eq_union_collar {B Q : Set X}
    (hB : ∀ x : B, ∃ Ψ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source)
    (hQ : ∀ x : Q, ∃ Φ : OpenPartialHomeomorph Q (EuclideanHalfSpace n), x ∈ Φ.source)
    {f : ((↑) '' boundary n Q : Set X) × unitInterval → X} (hf : Continuous f) (hi : Injective f)
    (h0 : ∀ s, f (s, 0) = s) (hQB : Q ⊆ B) (hfB : range f ⊆ B)
    (hQf : Q ∩ range f ⊆ (↑) '' boundary n Q) :
    ∃ O, IsOpen O ∧ B ∩ O = Q ∪ f '' {x | x.2 ≠ 1} := by
  classical
  let T := {p : Q × EuclideanHalfSpace 1 // p.2.1 0 = 0 ∨ p.1 ∈ boundary n Q}
  -- the half-line as an interval without its upper end
  have hpos (t : EuclideanHalfSpace 1) : 0 < 1 + t.1 0 := add_pos_of_pos_of_nonneg one_pos t.2
  let s (t : EuclideanHalfSpace 1) : unitInterval :=
    ⟨t.1 0 / (1 + t.1 0), div_nonneg t.2 (hpos t).le,
      div_le_one_of_le₀ (by linarith) (hpos t).le⟩
  have hs : Continuous s :=
    Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t => (hpos t).ne') _
  have hs0 (t) : s t = 0 ↔ t.1 0 = 0 := by
    rw [Subtype.ext_iff]
    exact div_eq_zero_iff.trans (or_iff_left (hpos t).ne')
  have hs1 (t) : s t ≠ 1 := fun h =>
    ((div_lt_one (hpos t)).2 (by linarith)).ne (congrArg Subtype.val h)
  have hsi {t t'} (h : s t = s t') : t = t' := by
    ext i
    rw [Subsingleton.elim i 0]
    have h' := (div_eq_div_iff (hpos t).ne' (hpos t').ne').1 (congrArg Subtype.val h)
    linarith
  have hsr (u : unitInterval) (hu : u ≠ 1) : ∃ t, s t = u := by
    have hu' : 0 < 1 - (u : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hu)
    refine ⟨⟨EuclideanSpace.single 0 (u / (1 - u)), ?_⟩, Subtype.ext ?_⟩
    · simpa using div_nonneg u.2.1 hu'.le
    · simp [s]
      field_simp
      ring
  -- a point of the manifold that is in the collar is a boundary point
  have hmem {x : Q} (hx : (x : X) ∈ range f) : x ∈ boundary n Q := by
    obtain ⟨y, hy, hyx⟩ := hQf ⟨x.2, hx⟩
    rwa [← Subtype.ext hyx]
  -- the manifold with the collar, mapped to the subspace
  let g (p : T) : X :=
    if hp : p.1.1 ∈ boundary n Q then f (⟨p.1.1, mem_image_of_mem _ hp⟩, s p.1.2) else p.1.1
  have hgC (p : T) (hp : p.1.1 ∈ boundary n Q) :
      g p = f (⟨p.1.1, mem_image_of_mem _ hp⟩, s p.1.2) := dif_pos hp
  have hgA (p : T) (hp : p.1.2.1 0 = 0) : g p = p.1.1 := by
    by_cases h : p.1.1 ∈ boundary n Q
    · rw [hgC p h, (hs0 _).2 hp, h0]
    · exact dif_neg h
  have hg : Continuous g := by
    rw [← continuousOn_univ, ← eq_univ_of_forall (s := {p : T | p.1.2.1 0 = 0} ∪
      {p : T | p.1.1 ∈ boundary n Q}) fun p => p.2]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
      ((isClosed_boundary_of_forall_exists_chart hQ).preimage (by fun_prop))
    · exact ContinuousOn.congr (f := fun p : T => (p.1.1 : X)) (by fun_prop) hgA
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun p : {p : T | p.1.1 ∈ boundary n Q} => p.1.1 :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (hf.comp (((continuous_subtype_val.comp (continuous_fst.comp hc)).subtype_mk
        fun p => mem_image_of_mem Subtype.val p.2).prodMk (hs.comp (continuous_snd.comp hc)))).congr
          fun p => (hgC p.1 p.2).symm
  have hgi : Injective g := by
    intro p q hpq
    by_cases hp : p.1.1 ∈ boundary n Q
    · have hq : q.1.1 ∈ boundary n Q := by
        by_contra hq
        rw [hgC p hp, hgA q (q.2.resolve_right hq)] at hpq
        exact hq (hmem (hpq ▸ mem_range_self _))
      rw [hgC p hp, hgC q hq] at hpq
      have h := hi hpq
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x => (x.1 : X)) h))
        (hsi (congrArg Prod.snd h)))
    · have hp' := p.2.resolve_right hp
      have hq : q.1.1 ∉ boundary n Q := by
        intro hq
        rw [hgA p hp', hgC q hq] at hpq
        exact hp (hmem (hpq ▸ mem_range_self _))
      have hq' := q.2.resolve_right hq
      rw [hgA p hp', hgA q hq'] at hpq
      exact Subtype.ext (Prod.ext (Subtype.ext hpq)
        (hsi (((hs0 _).2 hp').trans ((hs0 _).2 hq').symm)))
  have hgr : range g = Q ∪ f '' {x | x.2 ≠ 1} := by
    refine subset_antisymm (range_subset_iff.2 fun p => ?_) (union_subset (fun x hx => ?_) ?_)
    · by_cases hp : p.1.1 ∈ boundary n Q
      · exact hgC p hp ▸ .inr (mem_image_of_mem f (hs1 _))
      · exact hgA p (p.2.resolve_right hp) ▸ .inl p.1.1.2
    · exact ⟨⟨(⟨x, hx⟩, ⟨0, le_rfl⟩), .inl rfl⟩, hgA _ rfl⟩
    · rintro _ ⟨⟨⟨_, y, hy, rfl⟩, u⟩, hu, rfl⟩
      obtain ⟨t, rfl⟩ := hsr u hu
      exact ⟨⟨(y, t), .inr hy⟩, hgC _ hy⟩
  have hgB (p) : g p ∈ B :=
    union_subset hQB ((image_subset_range f _).trans hfB) (hgr.subset (mem_range_self p))
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (isOpenMap_of_injective_of_euclidean_charts
    (exists_chart_attachCollar hQ) hB (hg.codRestrict hgB) (hgi.codRestrict hgB)).isOpen_range
  refine ⟨O, hO, ?_⟩
  rw [← hgr, ← Subtype.image_preimage_coe, hO', ← range_comp]
  rfl

end TopManifold
