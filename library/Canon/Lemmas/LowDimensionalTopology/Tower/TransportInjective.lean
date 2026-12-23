/-
Developing coordinates on a part of a glued space with a transport.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.Injective

/-!
# Loops of a surface of developing coordinates under a transport

Telling the loops of a surface of developing coordinates apart needs no transport on all of a
glued space: a transport of the paths of the surface is enough, with places of the points of the
tetrahedra that follow it inside each tetrahedron and differ by the translation across each face.
So it applies to a gluing with coned boundary, whose apexes the surface avoids.

## Main results

* `LowDimensionalTopology.Tower.exists_polygonPotential_of_transport`: the developing function.
* `LowDimensionalTopology.Tower.homotopic_of_toFun_eq`: loops of one value are homotopic in the surface.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Surface NormalSurfaces
open NormalSurfaces.Haken
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {G H : Type*} [Group G] [Group H]

/-- The places follow a transport of the paths of a set inside each tetrahedron. -/
def FollowsInTetrahedra (U : Set g.space) (T : PathTransport U G)
    (place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G) : Prop :=
  ∀ (t : τ) {z z' : stdSimplex ℝ (Fin 4)} (δ : Path z z') {u v : U} (ρ : Path u v),
    (∀ r, (ρ r : g.space) = Quot.mk g.Glued ⟨t, δ r⟩) →
      place ⟨t, z⟩ * T.toFun ρ = place ⟨t, z'⟩

/-- The places of the points of a set differ across the faces by the translations. -/
def DiffersByTranslations (U : Set g.space) (place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G)
    (κ : τ × Fin 4 → G) : Prop :=
  ∀ (f : τ × Fin 4) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) f.2 = 0 →
    Quot.mk g.Glued ⟨f.1, z⟩ ∈ U → place ⟨f.1, z⟩ * (place (gluedPoint g f z))⁻¹ = κ f

/-- **The developing function of a surface with a transport.** -/
theorem exists_polygonPotential_of_transport {ι : Type} [Fintype ι]
    {P : PolygonPresentation S ι} {tet : ι → τ} {D : ι → Set (stdSimplex ℝ (Fin 4))}
    {φ : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
    (hlift : PresentationLift P tet D φ face) (hJ : JoinedCorners P univ)
    {T : PathTransport S G} (TH : PathTransport S H)
    {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G} (hplace : FollowsInTetrahedra S T place)
    {κ : τ × Fin 4 → G} (hκ : DiffersByTranslations S place κ)
    (hdev : ∀ F : P.Side × Bool → H, (∀ e, F (cornerSwap P e) = F e) →
      (∀ e : P.Side × Bool, (F (glueEnd P univ e))⁻¹ *
        F ((glueEnd P univ e).1, !(glueEnd P univ e).2) = (F e)⁻¹ * F (e.1, !e.2)) →
      ∃ Q : P.Side × Bool → G → H, (∀ e h, Q (cornerSwap P e) h = Q e h) ∧
        (∀ e h, Q (glueEnd P univ e) (h * κ (tet e.1.1, face e.1)) = Q e h) ∧
        ∀ e h, (Q e h)⁻¹ * Q (e.1, !e.2) h = (F e)⁻¹ * F (e.1, !e.2)) :
    ∃ Λ : S → G → H, ∀ i (w z : closedBall (0 : ℂ) 1) (δ : Path w z) (k : G),
      Λ (discMap P i z) (k * T.toFun (δ.map (discMap P i).continuous)) =
        Λ (discMap P i w) k * TH.toFun (δ.map (discMap P i).continuous) := by
  classical
  obtain ⟨A, hA⟩ := exists_discTransport (P := P) TH
  let F : P.Side × Bool → H := fun e => A e.1.1 (sideSpot e.1 (turnParam e.2 0))
  have hspot : ∀ e : P.Side × Bool,
      (sideSpot e.1 (turnParam e.2 0) : ℂ) = endCentre P e := fun e => rfl
  have hFswap : ∀ e, F (cornerSwap P e) = F e := fun e => by
    have key : ∀ (i j : ι) (w z : closedBall (0 : ℂ) 1), i = j → (w : ℂ) = z → A i w = A j z := by
      rintro i _ w z rfl h
      rw [Subtype.ext h]
    exact key _ _ _ _ (fst_cornerSwap e) (endCentre_cornerSwap e)
  have hFside : ∀ e : P.Side × Bool, (F e)⁻¹ * F (e.1, !e.2) =
      TH.toFun ((sidePart e.1 e.2 1).map (discMap P e.1.1).continuous) := fun ⟨s, b⟩ => by
    rw [inv_mul_eq_iff_eq_mul, show F (s, !b) = A s.1 (sideSpot s (turnParam b 1)) from by
      cases b <;> simp [F, turnParam]]
    exact (hA _ _).symm
  have hFedge : ∀ e : P.Side × Bool, (F (glueEnd P univ e))⁻¹ *
      F ((glueEnd P univ e).1, !(glueEnd P univ e).2) = (F e)⁻¹ * F (e.1, !e.2) := fun ⟨s, b⟩ => by
    rw [hFside, hFside, glueEnd_of_mem (mem_univ _)]
    exact toFun_sidePart_partner TH s b (right_mem_Icc.2 zero_le_one)
  obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := hdev F hFswap hFedge
  obtain ⟨K, hK⟩ := exists_polygonShift hFswap hQ₁ hQ
  let Λ₀ : ι → closedBall (0 : ℂ) 1 → G → H := fun i w k =>
    K i (k * (place ⟨tet i, φ i w⟩)⁻¹) * A i w
  have hside : ∀ (s : P.Side) (b : Bool) (k : G), ∀ t ∈ Icc (0 : ℝ) 1,
      Λ₀ (P.partner s).1 (sideSpot (P.partner s) (turnParam (xor b (P.flipped s)) t)) k =
        Λ₀ s.1 (sideSpot s (turnParam b t)) k := by
    intro s b k t ht
    have hmate := hlift.partner_point s _ (turnParam_mem_Icc (b := b).2 ht)
    rw [turnParam_turnParam, Bool.xor_comm] at hmate
    have hin : Quot.mk g.Glued ⟨tet s.1, φ s.1 (sideSpot s (turnParam b t))⟩ ∈ S := by
      rw [← hlift.map_eq s.1 _ (sideSpot s (turnParam b t)).2]
      exact (discMap P s.1 (sideSpot s (turnParam b t))).2
    have hκ' := hκ (tet s.1, face s) _
      (lift_mem_faceSet hlift s (turnParam_mem_Icc (b := b).2 ht)) hin
    rw [gluedPoint, ← hmate, ← hlift.partner_face s] at hκ'
    show K _ _ * A _ _ = K _ _ * A _ _
    rw [← hA _ (sidePart (P.partner s) (xor b (P.flipped s)) t), ← hA _ (sidePart s b t),
      toFun_sidePart_partner TH s b ht, ← mul_assoc, ← mul_assoc]
    congr 1
    show K _ _ * F (P.partner s, xor b (P.flipped s)) = K _ _ * F (s, b)
    rw [hK (P.partner s, xor b (P.flipped s)), hK (s, b)]
    conv_rhs => rw [← hQ₂]
    rw [glueEnd_of_mem (mem_univ _), ← hκ']
    congr 1
    simp only [sideSpot]
    group
  have hswap : ∀ e, Λ₀ (cornerSwap P e).1.1
      (sideSpot (cornerSwap P e).1 (turnParam (cornerSwap P e).2 0)) =
      Λ₀ e.1.1 (sideSpot e.1 (turnParam e.2 0)) := fun e => funext fun k => by
    show K _ _ * F (cornerSwap P e) = K _ _ * F e
    rw [hK, hK, hQ₁]
    simp only [hspot, fst_cornerSwap, endCentre_cornerSwap]
  obtain ⟨Λ, hΛ⟩ := exists_descent hJ Λ₀ (fun s b t ht => funext fun k => hside s b k t ht) hswap
  refine ⟨Λ, fun i w z δ k => ?_⟩
  have hT := hplace (tet i) (δ.map (hlift.continuousOn i).domRestrict)
    (δ.map (discMap P i).continuous) fun r => hlift.map_eq i _ (δ r).2
  simp only [Set.domRestrict_apply] at hT
  rw [hΛ, hΛ]
  simp only [Λ₀, ← hA i δ, ← hT]
  simp [mul_assoc]

variable [Finite τ] {x : τ × Fin 10 → ℕ}

/-- **Loops of developing connected coordinates with one value are homotopic in the surface.** -/
theorem homotopic_of_toFun_eq (h : g.HasPieceCoordinates S x) (hcon : g.IsConnectedCoordinates x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    {T : PathTransport S G} {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G}
    (hplace : FollowsInTetrahedra S T place) {κ : τ × Fin 4 → G}
    (hκ : DiffersByTranslations S place κ)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun ψ => κ (ψ.tetrahedron, ψ.face))
    {p : S} {γ γ' : Path p p} (hγ : T.toFun γ = T.toFun γ') : γ.Homotopic γ' := by
  classical
  have := g.t2Space_space
  have := Fintype.ofFinite τ
  choose D hD' hd hU using h
  have hdisj : ∀ i j : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i ≠ j → i.1 = j.1 →
      Disjoint (D i.1 i.2) (D j.1 j.2) := by
    rintro ⟨t, i⟩ ⟨t', j⟩ hne e
    obtain rfl : t = t' := e
    exact hd t fun e' => hne (congrArg (Sigma.mk t) e')
  have hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔
      ∃ i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i.1 = t ∧ y ∈ D i.1 i.2 := fun t y => by
    rw [hU t, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨t, i⟩, rfl, hi⟩, by rintro ⟨⟨t', i⟩, rfl, hi⟩; exact ⟨i, hi⟩⟩
  have h' : g.HasPieceCoordinates S x := fun t => ⟨D t, hD' t, hd t, hU t⟩
  obtain ⟨P, φ, face, hlift, -⟩ := exists_presentationLift (S := S)
    (fun i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)) => i.1) (fun i => i.2.1)
    (fun i => D i.1 i.2) (fun i => hD' i.1 i.2) hdisj hpart
  obtain ⟨ω, hωf, hω₀, hω₁, hω₂⟩ := exists_endFlagEquiv hlift hdisj hpart h' hoct hx
  choose e he using exists_planeChart_of_hasPieceCoordinates h'
  let _ : ChartedSpace ℂ S :=
    { atlas := univ
      chartAt := fun z => (e z).symm
      mem_chart_source := fun z => he z
      chart_mem_atlas := fun _ => mem_univ _ }
  have := isConnected_iff_connectedSpace.1 (isConnected_of_hasPieceCoordinates h' hcon hoct)
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let TH : PathTransport S (FundamentalGroup.Concat S p) := UniversalCover.pathTransport p
  obtain ⟨Λ, hΛ⟩ := exists_polygonPotential_of_transport hlift (joinedCorners_univ hlift hdisj)
    TH hplace hκ fun F hF₁ hF₂ => by
      obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := hD _ (fun ψ _ => F (ω.symm ψ))
        (fun ψ _ => by
          obtain ⟨c, rfl⟩ := ω.surjective ψ
          rw [← hω₁, ω.symm_apply_apply, ω.symm_apply_apply, hF₁])
        (fun ψ _ => by
          obtain ⟨c, rfl⟩ := ω.surjective ψ
          rw [← hω₂, ← hω₀, ← hω₀]
          simp only [ω.symm_apply_apply]
          exact hF₂ c)
      refine ⟨fun c => Q (ω c), fun c k => ?_, fun c k => ?_, fun c k => ?_⟩
      · show Q (ω (cornerSwap P c)) k = Q (ω c) k
        rw [hω₁]
        exact hQ₁ _ _
      · have := hQ₂ (ω c) k
        simp only [(hωf c).1, (hωf c).2] at this
        show Q (ω (glueEnd P univ c)) _ = Q (ω c) k
        rw [hω₂]
        exact this
      · have := hQ (ω c) k
        rw [← hω₀] at this
        simpa only [ω.symm_apply_apply] using this
  -- the transports on the surface as the whole of itself
  let inc : C((univ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  let lift : C(S, (univ : Set S)) := ⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩
  let _ : ChartedSpace ℂ (univ : Set S) :=
    { atlas := univ
      chartAt := fun z => (Homeomorph.Set.univ S).toOpenPartialHomeomorph.trans (e z.1).symm
      mem_chart_source := fun z => ⟨mem_univ _, he z.1⟩
      chart_mem_atlas := fun _ => mem_univ _ }
  have key := fun δ : Path (lift p) (lift p) => follows_of_discMap
    (S := (univ : Set S)) T (TH.comap inc) (Λ := fun y => Λ y)
    (ChartedSpace.semilocallySimplyConnected ℂ _) (fun i => lift.comp (discMap P i))
    (fun y => (P.cover y.1).imp fun i ⟨w, hw, hy⟩ => ⟨⟨w, hw⟩, Subtype.ext hy⟩)
    (fun i w z δ k => hΛ i w z δ k) δ 1
  have heq : TH.toFun γ = TH.toFun γ' := by
    have h1 := key (γ.map lift.continuous)
    have h2 := key (γ'.map lift.continuous)
    change Λ p (1 * T.toFun γ) = Λ p 1 * TH.toFun γ at h1
    change Λ p (1 * T.toFun γ') = Λ p 1 * TH.toFun γ' at h2
    rw [hγ, h2] at h1
    exact (mul_left_cancel h1).symm
  refine Path.Homotopic.Quotient.exact ?_
  simp only [TH, UniversalCover.pathTransport_apply] at heq
  let A := UniversalCover.anchor p p
  have h2 : (A.trans (Path.Homotopic.Quotient.mk γ)).trans A.symm =
      (A.trans (Path.Homotopic.Quotient.mk γ')).trans A.symm := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]
    exact MulOpposite.op_injective heq
  have h3 := congrArg (fun c => A.symm.trans c)
    ((Path.Homotopic.Quotient.trans_right_cancel_iff _).1 h2)
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h3
  exact h3

end LowDimensionalTopology.Tower

end
