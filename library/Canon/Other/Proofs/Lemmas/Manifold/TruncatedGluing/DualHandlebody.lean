import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.PlacedOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex

/-!
# The dual handlebody is connected

When the links of the vertices are connected and the space cut off at the ideal vertices is
connected, any two tetrahedra are joined through shared triangles, so the part of the complex
below height `1/2` is connected.

## Main results

* `Canon.TruncatedGluing.forall_tetrahedron_of_isPreconnected`
* `Canon.TruncatedGluing.isPreconnected_height_lt`
-/

noncomputable section

open Set Function

namespace Canon.TruncatedGluing

open ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {S : OrientedSingularManifold V} {I : Set V}

/-- In a connected truncated complex a property passing across the triangles holds at all
tetrahedra once it holds at one. -/
theorem forall_tetrahedron_of_isPreconnected
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (hconn : IsPreconnected (idealSpace S I)) (P : S.Simplex 3 → Prop)
    (step : ∀ t i, P t → P (coface S (t, i)).1) {t₀ : S.Simplex 3} (h₀ : P t₀)
    (t : S.Simplex 3) : P t := by
  by_contra ht
  let A : (S.Simplex 3 → Prop) → Set (ChainMail.Space S) := fun Q =>
    ⋃ u : {u // Q u}, {x | ∀ v, v ∉ u.1.vertices → x.1 v = 0}
  have hclosed : ∀ Q, IsClosed (A Q) := fun Q => isClosed_iUnion_of_finite fun u => by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_coord v) continuous_const
  have hmid : ∀ u, ∀ Q : S.Simplex 3 → Prop, Q u →
      (idealSpace S I ∩ A Q).Nonempty := fun u Q hu => by
    refine ⟨u.toRealization SimplexSphere.barycentre, fun v _ => ?_, mem_iUnion.2 ⟨⟨u, hu⟩,
      fun v hv => OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hv⟩⟩
    by_cases hv : v ∈ u.vertices
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      rw [OrderedSimplicialComplex.Simplex.toRealization_apply, SimplexSphere.barycentre_apply]
      norm_num
    · rw [OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero _ _ hv]
      norm_num
  have hcover : idealSpace S I ⊆ A P ∪ A fun u => ¬P u := fun x _ => by
    obtain ⟨s, hs, hsupp⟩ := exists_support x
    obtain ⟨u, hu⟩ := exists_tetrahedron_of_linked hlink hs
    have hxu : ∀ v, v ∉ u.vertices → x.1 v = 0 := fun v hv =>
      le_antisymm (not_lt.1 fun h => hv (hu ((hsupp v).2 h))) (coord_nonneg x v)
    by_cases hP : P u
    · exact Or.inl (mem_iUnion.2 ⟨⟨u, hP⟩, hxu⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨u, hP⟩, hxu⟩)
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hconn (A P) (A fun u => ¬P u) (hclosed _)
    (hclosed _) hcover (hmid t₀ P h₀) (hmid t (fun u => ¬P u) ht)
  obtain ⟨⟨u, hu⟩, hxu⟩ := mem_iUnion.1 hx
  obtain ⟨⟨u', hu'⟩, hxu'⟩ := mem_iUnion.1 hx'
  obtain ⟨s, hs, hsupp⟩ := exists_support x
  have hsub : ∀ w : S.Simplex 3, (∀ v, v ∉ w.vertices → x.1 v = 0) → s ⊆ w.vertices :=
    fun w hw v hv => by_contra fun hn => ((hsupp v).1 hv).ne' (hw v hn)
  exact hu' (forall_tetrahedron hlink (S.toAbstractSimplicialComplex.isRelLowerSet_faces hs).1 P
    (fun w i _ _ => step w i) (hsub u hxu) (hsub u' hxu') hu)

/-- **The dual handlebody is connected.** The part of a connected truncated complex below height
`1/2` is connected. -/
theorem isPreconnected_height_lt
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (hconn : IsPreconnected (idealSpace S I)) :
    IsPreconnected {x : ChainMail.Space S | height x < 1 / 2} := by
  set K := {x : ChainMail.Space S | height x < 1 / 2}
  rcases K.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; exact isPreconnected_empty
  set H := {c : Fin 4 → ℝ | c 0 + c 1 - 2 * c 2 < 1 / 2}
  have hHK : ∀ t σ, chamberMap t σ '' (Subtype.val ⁻¹' H) ⊆ K := fun t σ => by
    rintro _ ⟨c, hc, rfl⟩
    show height (chamberMap t σ c) < 1 / 2
    rw [height_chamberMap]
    exact hc
  let b : chamber := ⟨_, centre_mem_chamber⟩
  let c₀ : chamber := ⟨_, bandPoint_mem_chamber⟩
  have hcentre : ∀ t σ, chamberMap t σ b = chamberMap (T := S) t (Equiv.refl _) b := fun t σ => by
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ t.vertices
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      have hk : ∀ π : Equiv.Perm (Fin 4), (chamberMap t π b).1 (t k) = 1 / 4 := fun π => by
        rw [← π.apply_symm_apply k, chamberMap_apply]
        simp only [b]
        generalize π.symm k = m
        fin_cases m <;> simp
      rw [hk, hk]
    · rw [chamberMap_apply_of_notMem hv, chamberMap_apply_of_notMem hv]
  let q : S.Simplex 3 → ChainMail.Space S := fun t => chamberMap t (Equiv.refl _) b
  have hjoin : ∀ t σ (a : chamber), a.1 ∈ H →
      chamberMap t σ a ∈ connectedComponentIn K (q t) := fun t σ a ha => by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_image_chamberMap t σ (convex_halfSpace_lt isLinearMap_chamberHeight _))
      ?_ (hHK t σ) (mem_image_of_mem _ ha)
    show chamberMap t (Equiv.refl _) b ∈ _
    rw [← hcentre t σ]
    exact mem_image_of_mem _ (x := b) (show b.1 ∈ H by simp [H, b]; norm_num)
  have hc₀ : c₀.1 ∈ H := by simp [H, c₀]; norm_num
  have hstep : ∀ t i, connectedComponentIn K (q (coface S (t, i)).1) =
      connectedComponentIn K (q t) := fun t i => by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 3 i
    have h3 : σ 3 = i := Equiv.swap_apply_left 3 i
    let π : Equiv.Perm (Fin 4) := σ.trans (cofacePerm S (t, i))
    have e : chamberMap (coface S (t, i)).1 π c₀ = chamberMap t σ c₀ := by
      have hlast : ∀ {u : S.Simplex 3} {ρ : Equiv.Perm (Fin 4)},
          (chamberMap u ρ c₀).1 (u (ρ 3)) = 0 := fun {u ρ} => by
        rw [chamberMap_apply]; simp [c₀]
      have hmid : ∀ k, k ≠ (3 : Fin 4) → (coface S (t, i)).1.1 (π k) = t.1 (σ k) := fun k hk =>
        coface_vertex (t, i) fun e => hk (σ.injective (e.trans h3.symm))
      refine Subtype.ext (funext fun v => ?_)
      by_cases hv : ∃ k, k ≠ (3 : Fin 4) ∧ v = t (σ k)
      · obtain ⟨k, hk, rfl⟩ := hv
        rw [chamberMap_apply, ← hmid k hk, chamberMap_apply]
      · push Not at hv
        have h0 : (chamberMap t σ c₀).1 v = 0 := by
          rcases chamberMap_apply_cases (t := t) (σ := σ) (a := c₀) v with ⟨k, rfl⟩ | h
          · rw [show k = 3 from by_contra fun hk => hv k hk rfl]
            exact hlast
          · exact h
        rw [h0]
        rcases chamberMap_apply_cases (t := (coface S (t, i)).1) (σ := π) (a := c₀) v
          with ⟨k, rfl⟩ | h
        · rw [show k = 3 from by_contra fun hk => hv k hk (hmid k hk)]
          exact hlast
        · exact h
    rw [connectedComponentIn_eq (hjoin t σ c₀ hc₀),
      connectedComponentIn_eq (hjoin _ π c₀ hc₀), e]
  obtain ⟨t₀, σ₀, a₀, rfl⟩ :=
    exists_chamberMap_eq_of_height_lt (hx₀.trans (by norm_num) : height x₀ < 1)
  have hall : ∀ t, connectedComponentIn K (q t) = connectedComponentIn K (q t₀) :=
    forall_tetrahedron_of_isPreconnected hlink hconn _ (fun t i h => (hstep t i).trans h) rfl
  suffices hK : K = connectedComponentIn K (q t₀) from hK.symm ▸ isPreconnected_connectedComponentIn
  refine Subset.antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
  obtain ⟨t, σ, a, rfl⟩ :=
    exists_chamberMap_eq_of_height_lt (hx.trans (by norm_num) : height x < 1)
  rw [← hall t]
  refine hjoin t σ a (show a.1 0 + a.1 1 - 2 * a.1 2 < 1 / 2 from ?_)
  rw [← height_chamberMap (t := t) (σ := σ)]
  exact hx

end Canon.TruncatedGluing

end
