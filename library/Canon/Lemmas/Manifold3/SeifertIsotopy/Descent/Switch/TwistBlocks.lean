/-
The twist of a middle level, as a map of the blocks with its action on the letters.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.AbsorbTurn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistStage

/-!
# The twist of the blocks

Let the end `q` have multiplicity two and `α q + 2 d = 1`. In the blocks turned at `q` by `d` its
gluing is `1`, in those turned by `d - 1` it is `-1`. Absorbing the collar of `q` in the first,
exchanging the bottom with the third end, undoing this after a pair of cancelling turns and giving
the collar back in the second is an isotopy of `M` that keeps the middle level with its sides. On
the letters of the level it is, up to one conjugation, an explicit substitution.

## Main definitions

* `Manifold3.SeifertIsotopy.IsInducedHom`: a homomorphism induced by a map, up to the base point.

## Main results

* `Manifold3.SeifertBlocks.exists_twist`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homomorphism is the induced one, carried along a path to the base point. -/
def IsInducedHom {x : X} {y : Y} (f : C(X, Y))
    (φ : FundamentalGroup X x →* FundamentalGroup Y y) : Prop :=
  ∃ P : Path (f x) y, ∀ w, φ w = fundamentalGroupMulEquivOfPath P (map f x w)

/-- The map of the quarters is induced. -/
theorem Quarters.isInducedHom_mapHom (Q : Quarters X) (T : Quarters Y) (f : C(X, Y))
    (h0 : f (Q.corner 0) ∈ T.base) : IsInducedHom f (Q.mapHom T f h0) :=
  ⟨_, fun _ => rfl⟩

/-- Induced homomorphisms compose. -/
theorem IsInducedHom.comp {x : X} {y : Y} {z : Z} {f : C(X, Y)} {g : C(Y, Z)}
    {φ : FundamentalGroup X x →* FundamentalGroup Y y}
    {ψ : FundamentalGroup Y y →* FundamentalGroup Z z} (hψ : IsInducedHom g ψ)
    (hφ : IsInducedHom f φ) : IsInducedHom (g.comp f) (ψ.comp φ) := by
  obtain ⟨P, hP⟩ := hφ
  obtain ⟨R, hR⟩ := hψ
  refine ⟨(P.map g.continuous).trans R, fun w => ?_⟩
  rw [MonoidHom.comp_apply, hR, hP, map_fundamentalGroupMulEquivOfPath, map_comp_apply,
    fundamentalGroupMulEquivOfPath_trans]

/-- An induced homomorphism keeps what represents a free loop. -/
theorem IsInducedHom.representsLoop {x : X} {y : Y} {f : C(X, Y)}
    {φ : FundamentalGroup X x →* FundamentalGroup Y y} (hφ : IsInducedHom f φ)
    {w : FundamentalGroup X x} {c : C(Circle, X)} (h : RepresentsLoop w c) :
    RepresentsLoop (φ w) (f.comp c) := by
  obtain ⟨P, hP⟩ := hφ
  rw [hP]
  exact (representsLoop_mulEquivOfPath_iff P).2 (h.map f)

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup SeifertIsotopy.Quarters
open scoped Real ComplexConjugate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)

omit [T2Space M] in
/-- The identity between levels with the same height. -/
theorem exists_levelId {α' β' a' b' : Fin 3 → ℤ} (B' : SeifertBlocks o α' β' a' b') {ε : ℝ}
    (h : B'.height ε = B.height ε) :
    ∃ j : C(↥(B.height ε ⁻¹' {midValue}), ↥(B'.height ε ⁻¹' {midValue})), ∀ x, (j x : M) = x :=
  ⟨⟨fun x => ⟨x, h.symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩

omit [T2Space M] in
/-- **An absorption stage** carries the letters by the two substitutions. -/
theorem mapsTo_absorb {q : Fin 3} (hq : q ≠ 0) (hβ : β q = 2) {u : ℝ} (hu : u ≤ -2)
    {S S' : Set (Fin 3)} (hS : ∀ l, l ≠ q → (l ∈ S' ↔ l ∈ S)) (hSq : q ∈ S' ↔ q ∉ S)
    (hpow : (q ∈ S → α q = -1) ∧ (q ∉ S → α q = 1)) {g : M → M} (hg : B.IsWallTurn q u S g)
    {Q : Quarters (B.stdLevel u S)}
    (hQ : ∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t)
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c))
    {Q' : Quarters (B.stdLevel u S')}
    (hQ' : ∀ s t, Q'.quarter s t = B.signQuarter (B.stdLevel u S') s t)
    (hQc' : ∀ c, (Q'.corner c : M) = B.pants (cornerPoint u S' c))
    (f : C(B.stdLevel u S, B.stdLevel u S')) (hf : ∀ x, (f x : M) = g x)
    (h0 : f (Q.corner 0) ∈ Q'.base) :
    (q = 1 → Q.letters.MapsTo (Q.mapHom Q' f h0)
      (Q'.letters.U * Q'.letters.N⁻¹ * Q'.letters.N⁻¹) Q'.letters.V Q'.letters.S Q'.letters.N) ∧
    (q = 2 → Q.letters.MapsTo (Q.mapHom Q' f h0) Q'.letters.U
      (Q'.letters.V * Q'.letters.S⁻¹ * Q'.letters.N * Q'.letters.S⁻¹ * Q'.letters.N)
      Q'.letters.S Q'.letters.N) := by
  classical
  obtain ⟨-, ⟨r2, r3, r5⟩, -, -⟩ := Q'.coef_table
  have hexp : (if q ∈ S then -(2 * α q) else 2 * α q) = 2 := by
    by_cases h : q ∈ S
    · rw [if_pos h, hpow.1 h]; norm_num
    · rw [if_neg h, hpow.2 h]; norm_num
  constructor <;> rintro rfl
  · have h := hg.mapHom_coef B hu hq hβ hS hSq hQ hQc hQ' hQc' f hf h0 (k := 2)
      (by simp [cornerWall, wallStart])
    rw [hexp] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (h _ _ _).trans ?_ <;>
      simp only [cornerWall, letters, wallStart, wallEnd, Matrix.cons_val, r5, Bool.true_eq_false,
        and_self, and_false, false_and, if_true, if_false, Fin.reduceEq, zpow_two] <;> group
  · have h := hg.mapHom_coef B hu hq hβ hS hSq hQ hQc hQ' hQc' f hf h0 (k := 1)
      (by simp [cornerWall, wallStart])
    rw [hexp] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (h _ _ _).trans ?_ <;>
      simp only [cornerWall, letters, wallStart, wallEnd, Matrix.cons_val, r2, r3, Bool.true_eq_false,
        and_self, and_false, if_true, if_false, Fin.reduceEq, zpow_two] <;> group

/-- The image of a side under the inverse. -/
theorem image_inv_eq {X : Type*} [TopologicalSpace X] {k : X ≃ₜ X} {S T : Set X}
    (h : k '' S = T) : ⇑k⁻¹ '' T = S := by
  rw [← h]
  exact k.toEquiv.symm_image_image S

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
/-- The inverse of a homeomorphism of levels that agrees with one of the whole space. -/
theorem coe_symm_eq {X : Type*} [TopologicalSpace X] {A C : Set X} (e : A ≃ₜ C) (k : X ≃ₜ X)
    (h : ∀ x, (e x : X) = k x) (y : C) : (e.symm y : X) = k⁻¹ (y : X) := by
  conv_rhs => rw [← e.apply_symm_apply y, h]
  exact (k.symm_apply_apply _).symm

/-- **The first stage**: from the middle level through the standard one to that with the collar
of `q` absorbed. -/
theorem exists_absorb_stage {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {q : Fin 3} (hq : q ≠ 0) (hβ : β q = 2)
    (hα : α q = 1) {S : Set (Fin 3)} (hS : insert q {0} = S) {u : ℝ} (hu : u ≤ -4) :
    ∃ (k : M ≃ₜ M) (f : C(↥(B.height ε ⁻¹' {midValue}), B.stdLevel u S))
      (Q : Quarters ↥(B.height ε ⁻¹' {midValue})) (T : Quarters (B.stdLevel u S))
      (φ : FundamentalGroup _ (Q.corner 0) →* FundamentalGroup _ (T.corner 0)),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u S 1 ∧
      k '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u Sᶜ (-1) ∧
      (∀ x, (f x : M) = k x) ∧ B.IsLevelQuarters hg Q ∧
      (∀ s t, T.quarter s t = B.signQuarter (B.stdLevel u S) s t) ∧
      (∀ c, (T.corner c : M) = B.pants (cornerPoint u S c)) ∧ IsInducedHom f φ ∧
      (q = 1 → Q.letters.MapsTo φ (T.letters.U * T.letters.N⁻¹ * T.letters.N⁻¹) T.letters.V
        T.letters.S T.letters.N) ∧
      (q = 2 → Q.letters.MapsTo φ T.letters.U
        (T.letters.V * T.letters.S⁻¹ * T.letters.N * T.letters.S⁻¹ * T.letters.N)
        T.letters.S T.letters.N) := by
  have hu2 : u ≤ -2 := by linarith
  have hq0 : q ∉ ({0} : Set (Fin 3)) := hq
  have hSS : ∀ l, l ≠ q → (l ∈ S ↔ l ∈ ({0} : Set (Fin 3))) := fun l hl => by
    rw [← hS, mem_insert_iff, or_iff_right hl]
  have hqS : q ∈ S := hS ▸ mem_insert _ _
  obtain ⟨k, e, Q, Qs, h₁, -, hk, hlo, hhi, he, hlev, hQs, hQsc, hmap, -⟩ :=
    B.exists_middle_stage hε hε' hg hu
  obtain ⟨T, hT, hTc⟩ := B.exists_stdQuarters hu2 S
  obtain ⟨m, hm, hm1, hm2, hmL, hmW, -⟩ := B.exists_stage_absorb_level (Or.inl hα) hu hq0
  rw [hS] at hm1 hm2 hmL
  let fa : C(B.stdLevel u {0}, B.stdLevel u S) :=
    ⟨fun x => ⟨m x, hmL.le (mem_image_of_mem _ x.2)⟩,
      (m.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h0 : fa (Qs.corner 0) ∈ T.base := by
    rw [hmW.map_corner B (hβ ▸ even_two) hSS (iff_of_true hqS hq0) hQsc hTc fa fun _ => rfl]
    exact T.corner_mem _ _ _
  have hA := B.mapsTo_absorb hq hβ hu2 hSS (iff_of_true hqS hq0)
    ⟨fun h => absurd h hq0, fun _ => hα⟩ hmW hQs hQsc hT hTc fa (fun _ => rfl) h0
  refine ⟨m * k, fa.comp (e : C(_, _)), Q, T, _, hm.mul_one hk, ?_, ?_, fun x => ?_, hlev, hT, hTc,
    (Qs.isInducedHom_mapHom T fa h0).comp (Q.isInducedHom_mapHom Qs (e : C(_, _)) h₁),
    fun h => (hA.1 h).comp_keep hmap, fun h => (hA.2 h).comp_keep hmap⟩
  · rw [show ⇑(m * k) = m ∘ k from rfl, image_comp, hlo, hm1]
  · rw [show ⇑(m * k) = m ∘ k from rfl, image_comp, hhi, hm2]
  · show m (e x : M) = m (k x)
    rw [he]

/-- **The last stage**: the collar of `q` given back, and to the middle level. -/
theorem exists_emit_stage {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {q : Fin 3} (hq : q ≠ 0) (hβ : β q = 2)
    (hα : α q = -1) {S : Set (Fin 3)} (hS : insert q {0} = S) {u : ℝ} (hu : u ≤ -4) :
    ∃ (k : M ≃ₜ M) (f : C(B.stdLevel u S, ↥(B.height ε ⁻¹' {midValue})))
      (T : Quarters (B.stdLevel u S)) (Q : Quarters ↥(B.height ε ⁻¹' {midValue}))
      (φ : FundamentalGroup _ (T.corner 0) →* FundamentalGroup _ (Q.corner 0)),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' B.stdSide u S 1 = B.height ε ⁻¹' Iic midValue ∧
      k '' B.stdSide u Sᶜ (-1) = B.height ε ⁻¹' Ici midValue ∧
      (∀ x, (f x : M) = k x) ∧ B.IsLevelQuarters hg Q ∧
      (∀ s t, T.quarter s t = B.signQuarter (B.stdLevel u S) s t) ∧
      (∀ c, (T.corner c : M) = B.pants (cornerPoint u S c)) ∧ IsInducedHom f φ ∧
      (q = 1 → T.letters.MapsTo φ (Q.letters.U * Q.letters.N⁻¹ * Q.letters.N⁻¹) Q.letters.V
        Q.letters.S Q.letters.N) ∧
      (q = 2 → T.letters.MapsTo φ Q.letters.U
        (Q.letters.V * Q.letters.S⁻¹ * Q.letters.N * Q.letters.S⁻¹ * Q.letters.N)
        Q.letters.S Q.letters.N) := by
  have hu2 : u ≤ -2 := by linarith
  have hq0 : q ∉ ({0} : Set (Fin 3)) := hq
  have hqS : q ∈ S := hS ▸ mem_insert _ _
  have hSS : ∀ l, l ≠ q → (l ∈ ({0} : Set (Fin 3)) ↔ l ∈ S) := fun l hl => by
    rw [← hS, mem_insert_iff, or_iff_right hl]
  obtain ⟨k, e, Q, Qs, -, h₂, hk, hlo, hhi, he, hlev, hQs, hQsc, -, hmap⟩ :=
    B.exists_middle_stage hε hε' hg hu
  obtain ⟨T, hT, hTc⟩ := B.exists_stdQuarters hu2 S
  obtain ⟨m, hm, hm1, hm2, hmL, -, hmW⟩ := B.exists_stage_absorb_level (Or.inr hα) hu hq0
  rw [hS] at hm1 hm2 hmL hmW
  let fb : C(B.stdLevel u S, B.stdLevel u {0}) :=
    ⟨fun x => ⟨m.symm x, (image_inv_eq hmL).le (mem_image_of_mem _ x.2)⟩,
      (m.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hiff : q ∈ ({0} : Set (Fin 3)) ↔ q ∉ S := iff_of_false hq0 (not_not.2 hqS)
  have h0 : fb (T.corner 0) ∈ Qs.base := by
    rw [hmW.map_corner B (hβ ▸ even_two) hSS hiff hTc hQsc fb fun _ => rfl]
    exact Qs.corner_mem _ _ _
  have hA := B.mapsTo_absorb hq hβ hu2 hSS hiff ⟨fun _ => hα, fun h => absurd hqS h⟩ hmW hT hTc
    hQs hQsc fb (fun _ => rfl) h0
  obtain ⟨u', v', s', n'⟩ := hmap
  refine ⟨k⁻¹ * m⁻¹, (e.symm : C(_, _)).comp fb, T, Q, _, hk.inv_one.mul_one hm.inv_one, ?_, ?_,
    fun x => ?_, hlev, hT, hTc,
    (Qs.isInducedHom_mapHom Q (e.symm : C(_, _)) h₂).comp (T.isInducedHom_mapHom Qs fb h0),
    fun h => ?_, fun h => ?_⟩
  · rw [show ⇑(k⁻¹ * m⁻¹) = ⇑k⁻¹ ∘ ⇑m⁻¹ from rfl, image_comp, image_inv_eq hm1, image_inv_eq hlo]
  · rw [show ⇑(k⁻¹ * m⁻¹) = ⇑k⁻¹ ∘ ⇑m⁻¹ from rfl, image_comp, image_inv_eq hm2, image_inv_eq hhi]
  · exact coe_symm_eq e k he (fb x)
  · obtain ⟨a₁, b₁, c₁, d₁⟩ := hA.1 h
    exact ⟨by simp only [MonoidHom.comp_apply, a₁, map_mul, map_inv, u', n'],
      by simp only [MonoidHom.comp_apply, b₁, v'], by simp only [MonoidHom.comp_apply, c₁, s'],
      by simp only [MonoidHom.comp_apply, d₁, n']⟩
  · obtain ⟨a₁, b₁, c₁, d₁⟩ := hA.2 h
    exact ⟨by simp only [MonoidHom.comp_apply, a₁, u'],
      by simp only [MonoidHom.comp_apply, b₁, map_mul, map_inv, v', s', n'],
      by simp only [MonoidHom.comp_apply, c₁, s'], by simp only [MonoidHom.comp_apply, d₁, n']⟩

/-- **The stage of the cancelling turns**: from the standard level through the middle one to that
of the turned blocks. -/
theorem exists_turn_stage {α' a' : Fin 3 → ℤ} (B' : SeifertBlocks o α' β a' b) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) {m : Fin 3 → ℤ}
    (hm : m 1 + m 2 = 0)
    (hB' : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + Complex.arg (turnMap m z), z))
    (hheight : B'.height ε = B.height ε) {u : ℝ} (hu : u ≤ -4) :
    ∃ (k : M ≃ₜ M) (f : C(B.stdLevel u {0}, B'.stdLevel u {0}))
      (S : Quarters (B.stdLevel u {0})) (S' : Quarters (B'.stdLevel u {0}))
      (φ : FundamentalGroup _ (S.corner 0) →* FundamentalGroup _ (S'.corner 0)),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' B.stdSide u {0} 1 = B'.stdSide u {0} 1 ∧
      k '' B.stdSide u {0}ᶜ (-1) = B'.stdSide u {0}ᶜ (-1) ∧
      (∀ x, (f x : M) = k x) ∧
      (∀ s t, S.quarter s t = B.signQuarter (B.stdLevel u {0}) s t) ∧
      (∀ c, (S.corner c : M) = B.pants (cornerPoint u {0} c)) ∧
      (∀ s t, S'.quarter s t = B'.signQuarter (B'.stdLevel u {0}) s t) ∧
      (∀ c, (S'.corner c : M) = B'.pants (cornerPoint u {0} c)) ∧ IsInducedHom f φ ∧
      (m 1 = -1 → S.letters.MapsTo φ S'.letters.U S'.letters.V
        (S'.letters.U⁻¹ * S'.letters.S * S'.letters.V) (S'.letters.U⁻¹ * S'.letters.N)) ∧
      (m 1 = 1 → S.letters.MapsTo φ S'.letters.U (S'.letters.U⁻¹ * S'.letters.V * S'.letters.U)
        (S'.letters.S * S'.letters.V⁻¹ * S'.letters.U) (S'.letters.N * S'.letters.U)) := by
  obtain ⟨k, e, Q, S, -, h₁, hk, hlo, hhi, he, hlev, hS, hSc, -, hmap⟩ :=
    B.exists_middle_stage hε hε' hg hu
  obtain ⟨k', e', Q', S', h₂, -, hk', hlo', hhi', he', hlev', hS', hS'c, hmap', -⟩ :=
    B'.exists_middle_stage hε hε' hg hu
  obtain ⟨j, hj⟩ := B.exists_levelId B' hheight
  have h0 : j (Q.corner 0) ∈ Q'.base := by
    refine B.mem_base_middle B' hε hε' hg hB' hlev' j hj hm (k := 0) (n := 0) ?_
    rw [B.stripMap_middle_corner hε hε' hg hlev, if_pos Even.zero, stripCorner_neg_one.2.2.1]
  refine ⟨k' * k⁻¹, (e' : C(_, _)).comp (j.comp (e.symm : C(_, _))), S, S', _,
    hk'.mul_one hk.inv_one, ?_, ?_, fun x => ?_, hS, hSc, hS', hS'c,
    (Q'.isInducedHom_mapHom S' (e' : C(_, _)) h₂).comp ((Q.isInducedHom_mapHom Q' j h0).comp
      (S.isInducedHom_mapHom Q (e.symm : C(_, _)) h₁)), fun h1 => ?_, fun h1 => ?_⟩
  · rw [show ⇑(k' * k⁻¹) = k' ∘ ⇑k⁻¹ from rfl, image_comp, image_inv_eq hlo, ← hheight, hlo']
  · rw [show ⇑(k' * k⁻¹) = k' ∘ ⇑k⁻¹ from rfl, image_comp, image_inv_eq hhi, ← hheight, hhi']
  · show (e' (j (e.symm x)) : M) = k' (k⁻¹ (x : M))
    rw [he', hj, coe_symm_eq e k he]
  all_goals
    obtain ⟨U₁, V₁, S₁, N₁⟩ := hmap
    obtain ⟨U₂, V₂, S₂, N₂⟩ := hmap'
    have hC5 : _ = Q'.letters.U := B.mapHom_resected_five B' hε hε' hg hB' hlev' hlev j hj hm h0
    have hC4 := B.mapHom_resected_four B' hε hε' hg hB' hlev' hlev j hj hm h0
    have hC1 := B.mapHom_resected_one B' hε hε' hg hB' hlev' hlev j hj hm h0
    have hC2 := B.mapHom_resected_two B' hε hε' hg hB' hlev' hlev j hj hm
      (by omega : m 1 = 1 ∨ m 1 = -1) h0
    simp only [h1, neg_neg, Int.reduceNeg, Int.reduceDiv, Int.reduceAdd, zpow_zero, zpow_one,
      zpow_neg_one, inv_one, inv_inv, one_mul, mul_one] at hC1 hC2 hC4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [MonoidHom.comp_apply, U₁, V₁, S₁, N₁]
    all_goals simp only [letters] at hC5 U₂ V₂ S₂ N₂ ⊢
    all_goals first
      | simp only [hC5, U₂]
      | simp only [hC2, map_mul, map_inv, U₂, V₂]
      | simp only [hC1, map_mul, map_inv, U₂, V₂, S₂]
      | simp only [hC4, map_mul, map_inv, U₂, N₂]

/-- **The twist of the blocks**: an isotopy that keeps the middle level and its sides, with the
homomorphism it induces from the letters of the blocks turned at `q` by `d` to those of the blocks
turned by `d - 1`. -/
theorem exists_twist {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {q : Fin 3} (hq : q ≠ 0) (hβ : β q = 2) {d : ℤ}
    (hd : α q + 2 * d = 1) :
    ∃ (αm am αn an : Fin 3 → ℤ) (Bm : SeifertBlocks o αm β am b)
      (Bn : SeifertBlocks o αn β an b) (g : M ≃ₜ M)
      (f : C(↥(Bm.height ε ⁻¹' {midValue}), ↥(Bn.height ε ⁻¹' {midValue})))
      (Qm : Quarters ↥(Bm.height ε ⁻¹' {midValue}))
      (Qn : Quarters ↥(Bn.height ε ⁻¹' {midValue}))
      (φ : FundamentalGroup _ (Qm.corner 0) →* FundamentalGroup _ (Qn.corner 0)),
      (∀ ψ, ∀ z ∈ domain,
        Bm.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q d) z), z)) ∧
      (∀ ψ, ∀ z ∈ domain,
        Bn.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q (d - 1)) z), z)) ∧
      Bm.height ε = B.height ε ∧ Bn.height ε = B.height ε ∧
      Homeomorph.IsotopicThrough ⊤ g 1 ∧
      g '' (B.height ε ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic midValue ∧
      g '' (B.height ε ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici midValue ∧
      (∀ x, (f x : M) = g x) ∧ Bm.IsLevelQuarters hg Qm ∧ Bn.IsLevelQuarters hg Qn ∧
      IsInducedHom f φ ∧ ∃ K : FundamentalGroup _ (Qn.corner 0),
        (q = 1 → φ Qm.letters.U = K * (Qn.letters.V * Qn.letters.U⁻¹ * Qn.letters.S *
            Qn.letters.V * Qn.letters.S⁻¹) * K⁻¹ ∧ φ Qm.letters.V = K * Qn.letters.V * K⁻¹ ∧
          φ Qm.letters.S = K * (Qn.letters.S * Qn.letters.V⁻¹) * K⁻¹) ∧
        (q = 2 → φ Qm.letters.U = K * Qn.letters.U * K⁻¹ ∧
          φ Qm.letters.V = K * (Qn.letters.S⁻¹ * Qn.letters.U * Qn.letters.S * Qn.letters.V⁻¹ *
            Qn.letters.U) * K⁻¹ ∧
          φ Qm.letters.S = K * (Qn.letters.U⁻¹ * Qn.letters.S) * K⁻¹) := by
  obtain ⟨r, hr, hrq, hrS⟩ : ∃ r : Fin 3, r ≠ 0 ∧ r ≠ q ∧
      insert q {0} = ({r} : Set (Fin 3))ᶜ := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    · refine ⟨2, by decide, by decide, ?_⟩
      ext l; fin_cases l <;> simp
    · refine ⟨1, by decide, by decide, ?_⟩
      ext l; fin_cases l <;> simp
  set n : Fin 3 → ℤ := Pi.single q (d - 1) with hn
  set δ : Fin 3 → ℤ := Pi.single q 1 with hδ
  set μ : Fin 3 → ℤ := Pi.single q (-1) + Pi.single r 1 with hμ
  -- the blocks
  obtain ⟨Bn, hpn, htn, hhn⟩ := B.exists_resected n
  obtain ⟨Bm, hpm, htm, hhm⟩ := Bn.exists_resected δ
  obtain ⟨B', σ, u₀, s, -, hσ, hσb, hσc, hσr, hp', ht'⟩ := Bm.exists_permuted r 1
  obtain ⟨B'', hp'', ht'', hh''⟩ := B'.exists_resected μ
  set u := min u₀ (-4)
  have hu₀ : u ≤ u₀ := min_le_left _ _
  have hu4 : u ≤ -4 := min_le_right _ _
  have hu : u ≤ -2 := by linarith
  have hpm' : ∀ ψ, ∀ z ∈ domain,
      Bm.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q d) z), z) := by
    intro ψ z hz
    rw [pants_resected_resected B Bn Bm hpn hpm ψ hz, hn, hδ, ← Pi.single_add, sub_add_cancel]
  have hαn : α q - ![n 1 + n 2, -n 1, -n 2] q * β q = -1 := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals simp [hn, hβ]; linarith
  have hαm : (α q - ![n 1 + n 2, -n 1, -n 2] q * β q) - ![δ 1 + δ 2, -δ 1, -δ 2] q * β q = 1 := by
    rw [hαn]
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals simp [hδ, hβ]
  have hzero : ∀ {w : ℝ}, ‖(0 : ℂ)‖ ≤ Real.exp w := fun {w} => by
    simpa using (Real.exp_pos w).le
  have hcore' : ∀ j, ∃ e : ℝ, ∀ t, B'.torus j (t, 0) = Bm.torus (Equiv.swap 0 r j) (t + e, 0) :=
    fun j => by
      obtain ⟨e, c, h⟩ := ht' j
      exact ⟨e, fun t => by simpa [turnShift] using h t 0 hzero⟩
  have hcore'' : ∀ j, ∃ e : ℝ, ∀ t,
      B''.torus j (t, 0) = Bn.torus (Equiv.swap 0 r j) (t + e, 0) := fun j => by
    obtain ⟨e₁, c₁, h₁⟩ := ht'' j
    obtain ⟨e₂, hcore⟩ := hcore' j
    obtain ⟨e₃, c₃, h₃⟩ := htm (Equiv.swap 0 r j)
    refine ⟨e₁ + e₂ + e₃, fun t => ?_⟩
    have h := h₁ t 0 hzero
    simp only [turnShift, zero_mul] at h
    rw [h, hcore]
    have h := h₃ (t + e₁ + e₂) 0 hzero
    simp only [turnShift, zero_mul] at h
    rw [h]
    simp only [add_assoc]
  have hp1 : ∀ ψ, ∀ z ∈ domain, B'.pants (ψ, z) = Bm.pants (ψ + π, σ z) := fun ψ z hz => by
    rw [hp' ψ z hz, Int.cast_one, one_mul]
  have hwind : ∀ j, j ≠ 0 → turnWinding μ j + turnWinding δ (Equiv.swap 0 r j) = 0 := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals
      obtain rfl | rfl : r = 1 ∨ r = 2 := by fin_cases r <;> simp at hr ⊢
    all_goals
      intro j hj
      fin_cases j <;> simp [turnWinding, hμ, hδ, Equiv.swap_apply_def] at hj hrq ⊢
  have hμsum : μ 1 + μ 2 = 0 := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    all_goals
      obtain rfl | rfl : r = 1 ∨ r = 2 := by fin_cases r <;> simp at hr ⊢
    all_goals simp [hμ] at hrq ⊢
  -- the stages
  obtain ⟨ka, fa, Qm, Tm, φa, hka, hka1, hka2, hfa, hlevm, hTm, hTmc, hφa, hA1, hA2⟩ :=
    Bm.exists_absorb_stage hε hε' hg hq hβ hαm hrS hu4
  obtain ⟨kb, fb, Tn, Qn, φb, hkb, hkb1, hkb2, hfb, hlevn, hTn, hTnc, hφb, hB1, hB2⟩ :=
    Bn.exists_emit_stage hε hε' hg hq hβ hαn hrS hu4
  obtain ⟨kt, ft, S', S'', φt, hkt, hkt1, hkt2, hft, hS', hS'c, hS'', hS''c, hφt, hT1, hT2⟩ :=
    B'.exists_turn_stage B'' hε hε' hg hμsum hp'' (hh'' ε) hu4
  obtain ⟨fs, hfs, hsideS, hqs, hcs⟩ := Bm.exists_swap_stage B' hr hσ hσb hσc hσr hu hu₀ hp1
    hcore' hTm hTmc hS' hS'c
  obtain ⟨kR, fR, hkR, hfR, hsideR, hqR, hcR⟩ := Bn.exists_relabel_stage B'' hr hσ hσb hσc hσr
    hwind (fun ψ z hz => by rw [hp'' ψ z hz, hp1 _ z hz, hpm _ _ (hσb.mapsTo hz)]) hcore'' hu hu₀
    hS'' hS''c hTn hTnc
  have h0s : fs (Tm.corner 0) ∈ S'.base := hcs 0 ▸ S'.corner_mem _ _ _
  have h0R : fR (S''.corner 0) ∈ Tn.base := hcR 0 ▸ Tn.corner_mem _ _ _
  -- the sides
  have hH : Bm.height ε = B.height ε := (hhm ε).trans (hhn ε)
  have e1 : Equiv.swap (0 : Fin 3) r '' {0}ᶜ = ({r} : Set (Fin 3))ᶜ := by
    rw [image_compl_eq (Equiv.swap (0 : Fin 3) r).bijective, image_singleton,
      Equiv.swap_apply_left]
  have e2 : Equiv.swap (0 : Fin 3) r '' {0} = ({r} : Set (Fin 3)) := by
    rw [image_singleton, Equiv.swap_apply_left]
  have hlow : Bm.stdSide u ({r} : Set (Fin 3))ᶜ 1 = B'.stdSide u {0}ᶜ (-1) := by
    rw [hsideS, e1, neg_neg]
  have hup : Bm.stdSide u ({r} : Set (Fin 3))ᶜᶜ (-1) = B'.stdSide u {0} 1 := by
    rw [hsideS, e2, compl_compl]
  refine ⟨_, _, _, _, Bm, Bn, kb * (kR * (kt * ka)), fb.comp (fR.comp (ft.comp (fs.comp fa))),
    Qm, Qn, φb.comp ((S''.mapHom Tn fR h0R).comp (φt.comp ((Tm.mapHom S' fs h0s).comp φa))),
    hpm', hpn, hH, hhn ε, hkb.mul_one (hkR.mul_one (hkt.mul_one hka)), ?_, ?_, fun x => ?_,
    hlevm, hlevn, hφb.comp ((S''.isInducedHom_mapHom Tn fR h0R).comp
      (hφt.comp ((Tm.isInducedHom_mapHom S' fs h0s).comp hφa))), ?_⟩
  · simp only [show ∀ a b : M ≃ₜ M, ⇑(a * b) = a ∘ b from fun a b => rfl, image_comp]
    rw [← hH, hka1, hlow, hkt2, hsideR, e1, neg_neg, hkb1, hhn, hH]
  · simp only [show ∀ a b : M ≃ₜ M, ⇑(a * b) = a ∘ b from fun a b => rfl, image_comp]
    rw [← hH, hka2, hup, hkt1, hsideR, e2, show ({r} : Set (Fin 3)) = ({r} : Set (Fin 3))ᶜᶜ from
      (compl_compl _).symm, hkb2, hhn, hH]
  · show (fb (fR (ft (fs (fa x)))) : M) = kb (kR (kt (ka x)))
    rw [hfb, hfR, hft, hfs, hfa]
  -- the letters
  obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
  · obtain rfl : r = 2 := by fin_cases r <;> simp at hr hrq ⊢
    exact ⟨_, fun _ => Letters.mapsTo_twist_one _ _ _ _ _ _ (hA1 rfl)
      (Tm.mapHom_swap_two S' fs h0s hqs hcs) (hT1 (by simp [hμ]))
      (S''.mapHom_swap_two Tn fR h0R hqR hcR) (hB1 rfl), fun h => absurd h (by decide)⟩
  · obtain rfl : r = 1 := by fin_cases r <;> simp at hr hrq ⊢
    exact ⟨_, fun h => absurd h (by decide), fun _ => Letters.mapsTo_twist_two _ _ _ _ _ _
      (hA2 rfl) (Tm.mapHom_swap_one S' fs h0s hqs hcs) (hT2 (by simp [hμ]))
      (S''.mapHom_swap_one Tn fR h0R hqR hcR) (hB2 rfl)⟩

end Manifold3.SeifertBlocks

end
