/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinkPoly.Contraction
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Monodromy
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Transition
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent

/-!
# An obstructed homomorphism excludes spheres

A homomorphism of the loops of the zero set to a finite commutative group is carried by a cocycle
on the sheets.  If the state consisted of spheres the cocycle would be the difference of a
function of the circles, so it would lift to every group above, and with it the homomorphism.

* `NormalSurfaces.Haken.not_isSpherical_traceState`: the statement.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} {r₀ r₁ r₂ : Equiv.Perm Φ}

/-- The dual of a flag surface, with the ends and the polygons exchanged, is one. -/
theorem isFlagSurface_swap (h : IsFlagSurface r₀ r₁ r₂) : IsFlagSurface r₂ r₁ r₀ where
  invol₀ := h.invol₂
  invol₁ := h.invol₁
  invol₂ := h.invol₀
  ne₀ := h.ne₂
  ne₁ := h.ne₁
  ne₂ := h.ne₀
  comm φ := (h.comm φ).symm
  ne₀₂ φ := (h.ne₀₂ φ).symm

/-- The dual of a union of spheres is one. -/
theorem IsSpherical.swap (hs : IsSpherical r₀ r₁ r₂) : IsSpherical r₂ r₁ r₀ := by
  have hset : flagSetoid r₂ r₁ r₀ = flagSetoid r₀ r₁ r₂ := le_antisymm
    (flagSetoid_le (flagSetoid_apply₂ r₀ r₁ r₂) (flagSetoid_apply₁ r₀ r₁ r₂)
      (flagSetoid_apply₀ r₀ r₁ r₂))
    (flagSetoid_le (flagSetoid_apply₂ r₂ r₁ r₀) (flagSetoid_apply₁ r₂ r₁ r₀)
      (flagSetoid_apply₀ r₂ r₁ r₀))
  unfold IsSpherical defect eulerChar at hs ⊢
  rw [hset, Contraction.numCircles_comm r₁ r₀, Contraction.numCircles_comm r₂ r₀,
    Contraction.numCircles_comm r₂ r₁]
  omega

end NormalSurfaces.FlagMove

namespace NormalSurfaces.Haken

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {N : ℕ} {f : g.space → ℝ}
  (hf : IsInGeneralPosition g f) (hN : IsFine g f N)

omit [Finite τ] in
/-- A cocycle on the sheets takes one value on the zeros seen by a crossing and their mates. -/
theorem sheetCocycle_eq_of_sees {B : Type} [Group B]
    {θ : OverPoint g {x | f x = 0} → OverPoint g {x | f x = 0} → B}
    (hθ : IsSheetCocycle OverPoint.image θ) {φ : (traceState hf hN).Crossing}
    {a b : OverPoint g {x | f x = 0}} (ha : Sees hf hN φ a.1)
    (hb : b.1 = gluedPoint g (φ.tetrahedron, φ.face) a.1.2) :
    θ a b = θ (overCrossing hf hN φ) (overCrossing hf hN φ.sheetFlip) := by
  classical
  let S := faceSide f (φ.tetrahedron, φ.face) {0}
  let here : S → OverPoint g {x | f x = 0} := fun z => ⟨⟨φ.tetrahedron, z.1⟩, z.2.2⟩
  let there : S → OverPoint g {x | f x = 0} := fun z =>
    ⟨gluedPoint g (φ.tetrahedron, φ.face) z.1, (readTetrahedron_gluedPoint f z.2.1).trans z.2.2⟩
  have hhere : Continuous here :=
    ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp
      continuous_subtype_val).subtype_mk _
  have hthere : Continuous there :=
    ((continuous_gluedPoint g _).comp continuous_subtype_val).subtype_mk _
  let A : stdSimplex ℝ (Fin 4) → B := fun z =>
    if hz : z ∈ S then θ (here ⟨z, hz⟩) (there ⟨z, hz⟩) else 1
  have himage : ∀ z : S, (here z).image = (there z).image :=
    fun z => Subtype.ext (mk_gluedPoint (f := (φ.tetrahedron, φ.face)) z.2.1)
  have hA : ∀ z (hz : z ∈ S), ∀ᶠ w in 𝓝 z, w ∈ S → A w = A z := fun z hz => by
    have h := ((hhere.tendsto ⟨z, hz⟩).prodMk (hthere.tendsto ⟨z, hz⟩)).eventually
      (hθ.eventually_eq _ _ (himage ⟨z, hz⟩))
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    filter_upwards [h] with w hw hwS
    simp only [A, dif_pos hz, dif_pos hwS]
    exact hw ⟨w, hwS⟩ rfl (himage ⟨w, hwS⟩)
  obtain ⟨⟨t, z⟩, hz⟩ := a
  obtain rfl : t = φ.tetrahedron := ha.1
  have hzS : z ∈ S := ha.mem_zero
  have hc : crossingPlace hf hN φ ∈ S := (sees_crossingPlace hf hN φ).mem_zero
  have key := apply_eq_of_sees hA ha (sees_crossingPlace hf hN φ)
  simp only [A, dif_pos hzS, dif_pos hc] at key
  rw [show b = there ⟨z, hzS⟩ from Subtype.ext hb, show overCrossing hf hN φ.sheetFlip =
    there ⟨crossingPlace hf hN φ, hc⟩ from Subtype.ext (overCrossing_sheetFlip hf hN φ)]
  exact key

/-- The tetrahedron of a point over the zero set and the faces it lies on. -/
private def sideKey (a : OverPoint g {x | f x = 0}) : τ × Set (Fin 4) :=
  (a.1.1, {d | (a.1.2 : Fin 4 → ℝ) d = 0})

omit [Finite τ] in
/-- Two different points off the edges with one image have different sides. -/
private theorem sideKey_ne {a b : OverPoint g {x | f x = 0}} (hab : a.image = b.image)
    (hne : a ≠ b) (hE : ¬ IsOnEdge a.1) : sideKey a ≠ sideKey b := by
  intro h
  obtain ⟨d, hd, hb⟩ := exists_eq_gluedPoint hE (congrArg Subtype.val hab)
    (fun e' => hne (Subtype.ext e'))
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine g.partner_ne (a.1.1, d) (Prod.ext ((congrArg Sigma.fst hb).symm.trans h1.symm) ?_)
  refine (hd _).1 ((Set.ext_iff.1 h2 _).2 ?_)
  show (b.1.2 : Fin 4 → ℝ) _ = 0
  rw [hb]
  exact gluedPoint_apply_face ((hd d).2 rfl)

/-- The sides are constant near two different points off the edges with one image. -/
private theorem eventually_sideKey_eq {a b : OverPoint g {x | f x = 0}} (hab : a.image = b.image)
    (hne : a ≠ b) (hE : ¬ IsOnEdge a.1) : ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image →
      sideKey p.1 = sideKey a ∧ sideKey p.2 = sideKey b := by
  have := g.t2Space_space
  have hne' : ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1 ≠ p.2 := by
    obtain ⟨A, A', hA, hA', haA, hbA, hd⟩ := t2_separation hne
    filter_upwards [prod_mem_prod (hA.mem_nhds haA) (hA'.mem_nhds hbA)] with p hp hpe
    exact Set.disjoint_iff.1 hd ⟨hp.1, hpe.symm ▸ hp.2⟩
  have hzero : ∀ q : OverPoint g {x | f x = 0}, ∀ᶠ p in 𝓝 q, p.1.1 = q.1.1 ∧
      ∀ d, (p.1.2 : Fin 4 → ℝ) d = 0 → (q.1.2 : Fin 4 → ℝ) d = 0 := fun q => by
    refine (continuous_subtype_val.tendsto q).eventually (p := fun p => p.1 = q.1.1 ∧
      ∀ d, (p.2 : Fin 4 → ℝ) d = 0 → (q.1.2 : Fin 4 → ℝ) d = 0) ?_
    rw [Sigma.nhds_eq, eventually_map]
    refine Eventually.mono (eventually_all.2 fun d => ?_) fun z hz => ⟨rfl, hz⟩
    by_cases h0 : (q.1.2 : Fin 4 → ℝ) d = 0
    · exact Eventually.of_forall fun _ _ => h0
    · filter_upwards [((continuous_apply d).comp
        continuous_subtype_val).continuousAt.eventually_ne h0] with z hz hz0
      exact absurd hz0 hz
  -- near the pair the sides are constant
  have hsame : ∀ a b : OverPoint g {x | f x = 0}, a.image = b.image → a ≠ b → ¬ IsOnEdge a.1 →
      ∀ p q : OverPoint g {x | f x = 0}, p.image = q.image → p ≠ q → p.1.1 = a.1.1 →
      (∀ d, (p.1.2 : Fin 4 → ℝ) d = 0 → (a.1.2 : Fin 4 → ℝ) d = 0) → sideKey p = sideKey a := by
    intro a b hab hne hE p q hpq hpne ht hsub
    obtain ⟨d, hd, -⟩ := exists_eq_gluedPoint hE (congrArg Subtype.val hab)
      (fun e' => hne (Subtype.ext e'))
    refine (Prod.ext ht (Set.ext fun d' => ⟨hsub d', fun h' => ?_⟩))
    obtain rfl : d' = d := (hd d').1 h'
    by_contra h''
    exact hpne (Subtype.ext (eq_of_mk_eq_of_interior
      (fun d'' h => h'' ((hd d'').1 (hsub d'' h) ▸ h)) (congrArg Subtype.val hpq)))
  filter_upwards [hne', tendsto_fst.eventually (hzero a), tendsto_snd.eventually (hzero b)]
    with p hp hpa hpb hpe
  exact ⟨hsame a b hab hne hE p.1 p.2 hpe hp hpa.1 hpa.2, hsame b a hab.symm (Ne.symm hne)
    (fun e' => hE ((isOnEdge_iff (congrArg Subtype.val hab)).2 e')) p.2 p.1 hpe.symm
    (Ne.symm hp) hpb.1 hpb.2⟩

/-- A cocycle on the sheets of a union of spheres is the difference of a function of the
crossings that is constant on the circles, also between crossings with one image. -/
private theorem exists_crossingPotential {B : Type} [CommGroup B] [Finite B]
    {θ : OverPoint g {x | f x = 0} → OverPoint g {x | f x = 0} → B}
    (hθ : IsSheetCocycle OverPoint.image θ) (hsph : (traceState hf hN).IsSpherical) :
    ∃ e : (traceState hf hN).Crossing → B, (∀ φ, e φ.sideFlip = e φ) ∧
      (∀ φ, e φ.endFlip = e φ) ∧
      (∀ φ, θ (overCrossing hf hN φ) (overCrossing hf hN φ.sheetFlip) =
        e φ / e φ.sheetFlip) ∧
      ∀ φ ψ, (overCrossing hf hN φ).image = (overCrossing hf hN ψ).image →
        θ (overCrossing hf hN φ) (overCrossing hf hN ψ) = e φ / e ψ := by
  classical
  set Q := traceState hf hN
  set oc := overCrossing hf hN with hoc
  have hsheet : ∀ φ : Q.Crossing, (oc φ).image = (oc φ.sheetFlip).image :=
    image_overCrossing_sheetFlip hf hN
  have hQ : Finite Q.Crossing := State.instFiniteCrossing _
  let c : Q.Crossing → Additive B := fun φ => .ofMul (θ (oc φ.sheetFlip) (oc φ))
  have hcochain : IsCochain Q.sheetPerm Q.endPerm c := by
    refine ⟨fun φ => ?_, fun φ => ?_⟩
    · show Additive.ofMul (θ (oc φ.sheetFlip.sheetFlip) (oc φ.sheetFlip)) = _
      rw [State.Crossing.sheetFlip_sheetFlip, hθ.symm (hsheet φ).symm]
      rfl
    · show Additive.ofMul (θ (oc φ.endFlip.sheetFlip) (oc φ.endFlip)) = c φ
      obtain ⟨-, ht, hc, -, -⟩ := φ.isOtherEnd_endFlip
      rw [hθ.symm (hsheet φ.endFlip), sheetCocycle_eq_of_sees hf hN hθ (φ := φ)
        ((sees_endFlip_iff hf hN φ _).1 (sees_crossingPlace hf hN φ.endFlip))
        (by rw [hoc, overCrossing_sheetFlip, ht, hc]; rfl), ← hθ.symm (hsheet φ)]
  have hclosed : FlagSurface.IsClosed Q.sheetPerm Q.sidePerm c := by
    let w := Function.surjInv (OverPoint.surjective_image (g := g) (Z := {x | f x = 0}))
    refine isClosed_of_exists (P := fun φ => Additive.ofMul (θ (oc φ) (w (oc φ).image)))
      (fun φ => rfl) fun φ => ?_
    show Additive.ofMul (θ (oc φ.sheetFlip) (oc φ)) =
      Additive.ofMul (θ (oc φ.sheetFlip) (w (oc φ.sheetFlip).image) / θ (oc φ) (w (oc φ).image))
    rw [← hsheet φ, eq_div_iff_mul_eq'.mpr (hθ.mul (oc φ.sheetFlip) (oc φ) (w (oc φ).image)
      (hsheet φ).symm (Function.surjInv_eq _ _).symm)]
  have hsph' : FlagMove.IsSpherical Q.endPerm Q.sidePerm Q.sheetPerm := by
    unfold State.IsSpherical State.chi State.numComponents at hsph
    unfold FlagMove.IsSpherical FlagMove.defect
    rw [hsph]
    exact sub_self _
  obtain ⟨P, hP₁, hP₀, hP⟩ := hsph'.swap.exists_potential
    (FlagMove.isFlagSurface_swap Q.isFlagSurface) hcochain hclosed
  let e : Q.Crossing → B := fun φ => (P φ).toMul
  have he₁ : ∀ φ, e φ.sideFlip = e φ := fun φ => congrArg Additive.toMul (hP₁ φ)
  have he₀ : ∀ φ, e φ.endFlip = e φ := fun φ => congrArg Additive.toMul (hP₀ φ)
  have hm : ∀ φ, θ (oc φ) (oc φ.sheetFlip) = e φ / e φ.sheetFlip := fun φ => by
    have h : θ (oc φ.sheetFlip) (oc φ) = e φ.sheetFlip / e φ :=
      congrArg Additive.toMul (hP φ)
    rw [hθ.symm (hsheet φ).symm, h, inv_div]
  have he : ∀ φ ψ, oc ψ = oc φ → e ψ = e φ := fun φ ψ h => by
    rcases eq_or_eq_sideFlip_of_overCrossing_eq hf hN h with e' | e' <;> rw [e']
    exact he₁ φ
  have hedge : ∀ φ ψ, (oc φ).image = (oc ψ).image → θ (oc φ) (oc ψ) = e φ / e ψ := fun φ ψ h => by
    let S : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
      {q | ∃ χ', (oc χ').1 = q ∧ (oc φ).image = (oc χ').image ∧
        θ (oc φ) (oc χ') = e φ / e χ'}
    obtain ⟨ψ', hq, -, hψ'⟩ : (oc ψ).1 ∈ S := by
      refine mem_of_mk_eq (S := S) ?_
        (⟨φ, rfl, rfl, by rw [hθ.self, div_self']⟩ : (oc φ).1 ∈ S) (congrArg Subtype.val h)
      rintro p ⟨χ', rfl, himg, hχ⟩ q ⟨i, hi, hq, hx⟩
      obtain ⟨ω, hωc, hω⟩ := exists_overCrossing_eq hf hN (isOnEdge_overCrossing hf hN χ') hi
      refine ⟨ω.sheetFlip, ?_, ?_, ?_⟩
      · rw [hoc, overCrossing_sheetFlip, show ω.tetrahedron = (oc χ').1.1 from
          congrArg Sigma.fst (congrArg Subtype.val hω), hωc, show crossingPlace hf hN ω =
          (oc χ').1.2 from eq_of_heq (Sigma.ext_iff.1 (congrArg Subtype.val hω)).2]
        exact Sigma.ext hq (heq_of_eq (by
          ext m
          obtain ⟨m, rfl⟩ := (g.vertexMap ((oc χ').1.1, i)).surjective m
          simpa [gluedPoint] using (hx m).symm))
      · rw [himg, ← hsheet ω, hoc, hω]
      · have hω' : oc ω = oc χ' := hω
        rw [← hθ.mul _ (oc χ') _ himg (by rw [← hsheet ω, hω']), hχ, ← hω', hm, ← he χ' ω hω',
          div_mul_div_cancel]
    rw [← Subtype.ext hq, hψ', he ψ' ψ (Subtype.ext hq.symm)]
  exact ⟨e, he₁, he₀, hm, hedge⟩

variable [PathConnectedSpace g.space] [LocallyPathConnectedSpace {x : g.space | f x = 0}]

/-- **A state whose zero set has an obstructed homomorphism is not a union of spheres.** -/
theorem not_isSpherical_traceState (hs : SemilocallySimplyConnected g.space)
    (hinj : ∀ (x : {x : g.space | f x = 0}) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) → γ.Homotopic (Path.refl x))
    (hob : HasObstructedHom {x : g.space | f x = 0}) : ¬ (traceState hf hN).IsSpherical := by
  classical
  intro hsph
  obtain ⟨B, W, hB, hW, hBfin, -, π, x, χ, hπ, hno⟩ := hob
  have hZ : IsClosed {x : g.space | f x = 0} := isClosed_eq hf.continuous continuous_const
  obtain ⟨θ, hθ, hlift⟩ := exists_sheetCocycle_of_hom χ hs hinj hZ
  set Q := traceState hf hN
  set oc := overCrossing hf hN with hoc
  obtain ⟨e, he₁, he₀, hm, hedge⟩ := exists_crossingPotential hf hN hθ hsph
  -- the cocycle above
  obtain ⟨n, ⟨ι⟩⟩ := Finite.exists_equiv_fin (τ × Set (Fin 4))
  let key : OverPoint g {x | f x = 0} → Fin n := fun a => ι (sideKey a)
  let σ : B → W := Function.surjInv hπ
  have hσ : ∀ b, π (σ b) = b := Function.surjInv_eq hπ
  let x₀ : g.space := x.1
  let F : Q.Crossing → FundamentalGroup g.space x₀ → W := fun φ _ => σ (e φ)
  let U : OverPoint g {x | f x = 0} → OverPoint g {x | f x = 0} →
      FundamentalGroup g.space x₀ → W :=
    fun a b _ => if key a < key b then σ (θ a b) else (σ (θ b a))⁻¹
  have hF₁ : ∀ φ h, F φ.sideFlip h = F φ h := fun φ _ => congrArg σ (he₁ φ)
  have hF₂ : ∀ (φ : Q.Crossing) h,
      (F φ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)))⁻¹ *
        F φ.sheetFlip.endFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)) =
        (F φ h)⁻¹ * F φ.endFlip h := fun φ _ => by
    simp only [F, he₀, inv_mul_cancel]
  have hU : ∀ a b : OverPoint g {x | f x = 0}, a.image = b.image → a ≠ b → ¬ IsOnEdge a.1 →
      ∀ h, U a b h * U b a (h * shift x₀ a.1 b.1) = 1 := fun a b hab hne hE _ => by
    rcases lt_or_gt_of_ne (a := key a) (b := key b) (ι.injective.ne (sideKey_ne hab hne hE))
      with h | h
    · simp only [U, if_pos h, if_neg h.not_gt, mul_inv_cancel]
    · simp only [U, if_pos h, if_neg h.not_gt, inv_mul_cancel]
  have hUev : ∀ a b : OverPoint g {x | f x = 0}, a.image = b.image → a ≠ b → ¬ IsOnEdge a.1 →
      ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image → U p.1 p.2 = U a b := fun a b hab hne hE => by
    have hswap : Tendsto Prod.swap (𝓝 a ×ˢ 𝓝 b) (𝓝 b ×ˢ 𝓝 a) :=
      tendsto_snd.prodMk tendsto_fst
    filter_upwards [eventually_sideKey_eq hab hne hE, hθ.eventually_eq a b hab,
      hswap.eventually (hθ.eventually_eq b a hab.symm)] with p hp h₁ h₂ hpe
    funext h
    simp only [U, key, (hp hpe).1, (hp hpe).2, h₁ hpe,
      show θ p.2 p.1 = θ b a from h₂ hpe.symm]
  have hconst : ∀ a b h, transition hf hN x₀ F U a b h = transition hf hN x₀ F U a b 1 :=
    fun a b h => by
      simp only [transition, edgeValue, F, U]
  let T : OverPoint g {x | f x = 0} → OverPoint g {x | f x = 0} → W :=
    fun a b => transition hf hN x₀ F U a b 1
  have hT : IsSheetCocycle OverPoint.image T := by
    refine ⟨fun a b d h h' => ?_, fun a b h => ?_⟩
    · show transition hf hN x₀ F U a b 1 * transition hf hN x₀ F U b d 1 =
        transition hf hN x₀ F U a d 1
      rw [← transition_mul hf hN x₀ F U hF₁ hF₂ hU a b d h h' 1, hconst b d (1 * _)]
    · filter_upwards [eventually_transition_eq hf hN x₀ F U hF₁ hF₂ hUev hs a b h] with p hp hpe
      exact congrFun (hp hpe) 1
  have hπT : ∀ a b, a.image = b.image → π (T a b) = θ a b := fun a b hab => by
    by_cases hE : IsOnEdge a.1
    · obtain ⟨u, v, -, hu, -⟩ := id hE
      obtain ⟨φ, -, rfl⟩ := exists_overCrossing_eq hf hN hE hu
      obtain ⟨u', v', -, hu', -⟩ := (isOnEdge_iff (congrArg Subtype.val hab)).1 hE
      obtain ⟨ψ, -, rfl⟩ := exists_overCrossing_eq hf hN
        ((isOnEdge_iff (congrArg Subtype.val hab)).1 hE) hu'
      simp only [T, transition, if_pos hE, edgeValue_overCrossing hf hN x₀ F hF₁, F]
      rw [map_mul, map_inv, hσ, hσ, ← div_eq_mul_inv]
      exact (hedge φ ψ hab).symm
    by_cases heq : a = b
    · subst heq
      show π (transition hf hN x₀ F U a a 1) = _
      rw [transition_self, map_one, hθ.self]
    by_cases hsee : ∃ φ : Q.Crossing, Sees hf hN φ a.1
    · obtain ⟨φ, hφ⟩ := hsee
      obtain ⟨d, hd, hb⟩ := exists_eq_gluedPoint hE (congrArg Subtype.val hab)
        (fun e' => heq (Subtype.ext e'))
      have hb' : b.1 = gluedPoint g (φ.tetrahedron, φ.face) a.1.2 := by
        rw [hb, show φ.face = d from (hd _).1 hφ.mem_zero.1, hφ.1]
      show π (transition hf hN x₀ F U a b 1) = _
      rw [transition_of_sees hf hN x₀ F U hF₁ hF₂ hφ hb',
        sheetCocycle_eq_of_sees hf hN hθ hφ hb', hm, map_mul, map_inv, hσ, hσ, ← div_eq_mul_inv]
    · show π (transition hf hN x₀ F U a b 1) = _
      unfold transition
      rw [if_neg hE, if_neg heq, dif_neg hsee]
      by_cases hk : key a < key b
      · simp only [U, if_pos hk, hσ]
      · simp only [U, if_neg hk, map_inv, hσ]
        exact (hθ.symm hab.symm).symm
  obtain ⟨ψ, hψ⟩ := hlift π T hT hπT
  exact hno ψ hψ

end NormalSurfaces.Haken
