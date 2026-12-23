import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.EndFlags
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.PolygonPotential
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Published3.NormalSurface.NumComponents

/-!
# The components of a normal surface as classes of flags

The surface with given coordinates is made of polygons, whose ends are the flags of the
coordinates.  Going round a polygon and across a glued side joins the flags of one component, and
only these.

## Main results

* `Published3.Links.FlagComponents.card_connectedComponents`: a surface has as many components as
  its flags have classes.
* `Published3.Links.FlagComponents.numFlagComponents_eq`: the number of classes of flags is the
  number of components given by the coordinates.
-/

namespace Published3.Links.FlagComponents

open Set Metric _root_.NormalSurface TetrahedralGluing NormalSurfaces Surface FlagSurface

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}

/-- **A surface made of pieces** has as many connected components as its flags have classes. -/
theorem card_connectedComponents {S : Set g.space} (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    Nat.card (ConnectedComponents S) = numFlagComponents g hx := by
  have := g.t2Space_space
  have := Fintype.ofFinite τ
  choose D hD hd hU using h
  let D' : (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)) :=
    fun i => D i.1 i.2
  have hdisj : ∀ i j : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i ≠ j → i.1 = j.1 →
      Disjoint (D' i) (D' j) := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ hne e
    obtain rfl : t = t' := e
    exact hd t fun e' => hne (congrArg (Sigma.mk t) e')
  have hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔
      ∃ i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i.1 = t ∧ y ∈ D' i := fun t y => by
    rw [hU t, mem_iUnion]
    exact ⟨fun ⟨p, hp⟩ => ⟨⟨t, p⟩, rfl, hp⟩, fun ⟨⟨t', p⟩, e, hp⟩ => by
      obtain rfl : t' = t := e
      exact ⟨p, hp⟩⟩
  obtain ⟨P, φ, face, hlift, -⟩ := exists_presentationLift (S := S)
    (fun i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)) => i.1) (fun i => i.2.1) D'
    (fun i => hD i.1 i.2) hdisj hpart
  obtain ⟨ω, -, hend, hswap, hglue⟩ := Haken.exists_endFlagEquiv hlift hdisj hpart
    (fun t => ⟨D t, hD t, hd t, hU t⟩) hoct hx
  let r := flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx)
  have h0 : ∀ i, 0 < P.sides i := fun i => by have := P.two_le i; omega
  let K : P.Side × Bool → Quotient r := fun e => Quotient.mk r (ω e)
  have hKend : ∀ e : P.Side × Bool, K (e.1, !e.2) = K e := fun e =>
    Quotient.sound (hend e ▸ Setoid.symm' _ (flagSetoid_apply₀ _ _ _ (ω e)))
  have hKswap : ∀ e, K (cornerSwap P e) = K e := fun e =>
    Quotient.sound (hswap e ▸ Setoid.symm' _ (flagSetoid_apply₁ _ _ _ (ω e)))
  have hKglue : ∀ e, K (glueEnd P univ e) = K e := fun e =>
    Quotient.sound (hglue e ▸ Setoid.symm' _ (flagSetoid_apply₂ _ _ _ (ω e)))
  let k : (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) → Quotient r := fun i => K (⟨i, 0, h0 i⟩, false)
  have hk : ∀ e : P.Side × Bool, K e = k e.1.1 := fun ⟨⟨i, l⟩, b⟩ =>
    Haken.eq_of_forall_step hKswap hKend i l b (h0 i)
  -- the class of a point of the surface
  obtain ⟨F, hF⟩ := Haken.exists_descent (joinedCorners_univ hlift hdisj) (fun i _ => k i)
    (fun s b _ _ => by
      have := hKglue (s, b)
      rwa [glueEnd_of_mem (mem_univ _), hk, hk] at this)
    fun e => congrArg k (fst_cornerSwap e)
  have hfib : ∀ c, F ⁻¹' {c} = ⋃ i ∈ {i | k i = c}, P.map i '' closedBall 0 1 := fun c => by
    ext y
    obtain ⟨i, w, hw, rfl⟩ := P.cover y
    simp only [mem_iUnion₂]
    refine ⟨fun hy => ⟨i, (hF i ⟨w, hw⟩).symm.trans hy, mem_image_of_mem _ hw⟩, ?_⟩
    rintro ⟨j, rfl, z, hz, hzw⟩
    exact hzw ▸ hF j ⟨z, hz⟩
  have hcl : ∀ c, IsClosed (F ⁻¹' {c}) := fun c => hfib c ▸
    (toFinite _).isClosed_biUnion fun i _ =>
      ((isCompact_closedBall 0 1).image_of_continuousOn (P.continuousOn i)).isClosed
  have : Finite (Quotient r) := Finite.of_surjective K fun c => by
    obtain ⟨ψ, rfl⟩ := Quotient.exists_rep c
    exact ⟨ω.symm ψ, congrArg _ (ω.apply_symm_apply ψ)⟩
  have hloc : IsLocallyConstant F := IsLocallyConstant.iff_isOpen_fiber.2 fun c => by
    rw [← isClosed_compl_iff, show (F ⁻¹' {c})ᶜ = ⋃ c' ∈ ({c}ᶜ : Set _), F ⁻¹' {c'} by ext; simp]
    exact (toFinite _).isClosed_biUnion fun c' _ => hcl c'
  -- the component of a polygon
  have hpoly : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, (P.map i w : ConnectedComponents S) = P.map i 0 :=
    fun i w hw => ConnectedComponents.coe_eq_coe'.2 <|
      (((convex_closedBall (0 : ℂ) 1).isPreconnected).image _
        (P.continuousOn i)).subset_connectedComponent (mem_image_of_mem _ (by simp))
        (mem_image_of_mem _ hw)
  let C : P.Side × Bool → ConnectedComponents S := fun e => P.map e.1.1 0
  have hC : r ≤ Setoid.ker (C ∘ ω.symm) := by
    refine flagSetoid_le (fun ψ => ?_) (fun ψ => ?_) fun ψ => ?_
    all_goals obtain ⟨e, rfl⟩ := ω.surjective ψ
    · rw [← hend]
      simp [Setoid.ker_def, C]
    · rw [← hswap]
      simp [Setoid.ker_def, C, fst_cornerSwap]
    · rw [← hglue]
      simp only [Setoid.ker_def, Function.comp_apply, Equiv.symm_apply_apply, C]
      rw [glueEnd_of_mem (mem_univ _), ← hpoly _ _ (rim_mem_closedBall _ _),
        P.glue e.1 0 (left_mem_Icc.2 zero_le_one), hpoly _ _ (rim_mem_closedBall _ _)]
  let := (⊥ : TopologicalSpace (Quotient r))
  have : DiscreteTopology (Quotient r) := ⟨rfl⟩
  refine Nat.card_congr (Equiv.ofBijective hloc.continuous.connectedComponentsLift ⟨?_, ?_⟩)
  · intro a b hab
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe b
    obtain ⟨i, w, hw, rfl⟩ := P.cover y
    obtain ⟨j, v, hv, rfl⟩ := P.cover z
    have hij : k i = k j := (hF i ⟨w, hw⟩).symm.trans (Eq.trans hab (hF j ⟨v, hv⟩))
    have := hC (Quotient.exact hij)
    rw [hpoly i w hw, hpoly j v hv]
    simpa [Setoid.ker_def, C] using this
  · intro c
    obtain ⟨ψ, rfl⟩ := Quotient.exists_rep c
    obtain ⟨e, rfl⟩ := ω.surjective ψ
    exact ⟨P.map e.1.1 0, (hF e.1.1 ⟨0, by simp⟩).trans (hk e).symm⟩

/-- **The number of classes of flags** of coordinates with at most one octagon in each tetrahedron
is the number of components of the surface that they describe. -/
theorem numFlagComponents_eq (hc : IsCompatible x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    numFlagComponents g hx = Published3.NormalSurface.numComponents g x := by
  obtain ⟨S, hS⟩ := g.exists_hasPieceCoordinates_of_solves hx hc hoct
  have key : {n | ∃ S : Set g.space, g.HasPieceCoordinates S x ∧
      Nat.card (ConnectedComponents S) = n} = {numFlagComponents g hx} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨S, hS, card_connectedComponents hS hoct hx⟩,
      fun _ ⟨_, hS', hn⟩ => hn ▸ card_connectedComponents hS' hoct hx⟩
  rw [Published3.NormalSurface.numComponents, key, csInf_singleton]

end Published3.Links.FlagComponents
