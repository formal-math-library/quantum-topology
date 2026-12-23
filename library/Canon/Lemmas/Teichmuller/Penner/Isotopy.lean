/-
A homeomorphism of a punctured surface that lifts to an equivariant map keeping the cusps is
isotopic to the identity.
-/
import Canon.Lemmas.QuantumTrace.Isotopy.SameLift
import Canon.Lemmas.Surface.IdealRealization.FaceIsotopy
import Canon.Lemmas.Surface.IdealRealization.SideVertex
import Canon.Lemmas.FareySet.Faces
import Canon.Lemmas.FareySet.LiftTranslates

/-!
# Equivariant homeomorphisms of the universal cover and isotopy

Let the Farey set of a surface `S` be given by an ideal triangulation `T` on it, with universal
cover `p : E → S`, deck group `G` and cusps `C`.  A homeomorphism `Φ` of `E` that commutes with
`G` covers a homeomorphism `h` of `S`.  If `Φ` keeps the neighbourhoods of every cusp, then `h`
is isotopic to the identity: `h` carries an ideal triangulation under `T` to one with the same
lift, so by `FareySet.exists_homeomorph_faceMap_of_label_eq_map` an isotopy brings it back, face
by face and side by side, and a homeomorphism keeping all sides is isotopic to the identity.

The condition on the cusps holds by itself when every cusp is fixed by a deck transformation
other than the identity, as on a surface whose ends are all punctures: such a transformation
fixes only one cusp, and the image of the cusp under `Φ` is fixed by it too.

## Main results

* `FareySet.IdealTriangulation.exists_homeomorph_comp_eq`: equivariant maps descend.
* `FareySet.IdealTriangulation.isotopicB_refl_of_lift`: the Baer-type statement.
* `FareySet.IdealTriangulation.isotopicB_refl_of_commute`: the form for punctured surfaces.
-/

open Filter Topology Set Surface

namespace FareySet

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

omit [SimplyConnectedSpace E] in
/-- A homeomorphism of the cover that commutes with the deck group covers a homeomorphism of the
surface. -/
theorem exists_homeomorph_comp_eq (hp : IsQuotientCoveringMap p G) (Φ : E ≃ₜ E)
    (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) :
    ∃ h : S ≃ₜ S, ∀ e, h (p e) = p (Φ e) := by
  have key : ∀ a b : E, p a = p b → p (Φ a) = p (Φ b) := by
    intro a b hab
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hab
    exact hp.apply_eq_iff_mem_orbit.2 ⟨g, (hΦ g b).symm⟩
  have key' : ∀ a b : E, p a = p b → p (Φ.symm a) = p (Φ.symm b) := by
    intro a b hab
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hab
    refine hp.apply_eq_iff_mem_orbit.2 ⟨g, Φ.injective ?_⟩
    simp [hΦ]
  have hq := hp.toIsQuotientMap
  obtain ⟨r, hr⟩ := hq.surjective.hasRightInverse
  have e1 : ∀ e, p (Φ (r (p e))) = p (Φ e) := fun e => key _ _ (hr (p e))
  have e2 : ∀ e, p (Φ.symm (r (p e))) = p (Φ.symm e) := fun e => key' _ _ (hr (p e))
  refine ⟨⟨⟨fun s => p (Φ (r s)), fun s => p (Φ.symm (r s)), fun s => ?_, fun s => ?_⟩, ?_, ?_⟩,
    e1⟩
  · obtain ⟨e, rfl⟩ := hq.surjective s
    simp only [e1, e2, Homeomorph.symm_apply_apply]
  · obtain ⟨e, rfl⟩ := hq.surjective s
    simp only [e1, e2, Homeomorph.apply_symm_apply]
  · refine hq.continuous_iff.2 ?_
    exact (hq.continuous.comp Φ.continuous).congr fun e => (e1 e).symm
  · refine hq.continuous_iff.2 ?_
    exact (hq.continuous.comp Φ.symm.continuous).congr fun e => (e2 e).symm

/-- An equivariant lift keeps every cusp that is fixed by a deck transformation other than the
identity. -/
theorem tendsto_cusp_of_smul_eq (T : IdealTriangulation G p cusp ι) (h : S ≃ₜ S) (Φ : E ≃ₜ E)
    (hh : ∀ e, h (p e) = p (Φ e)) (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) {c : C} {g : G}
    (hg : g ≠ 1) (hgc : g • c = c) : Tendsto Φ (cusp c) (cusp c) := by
  obtain ⟨d, hd⟩ := T.exists_tendsto_cusp h Φ hh c
  by_contra hcd
  have hne : c ≠ d := by
    rintro rfl
    exact hcd hd
  have := T.cusp_neBot c
  have h1 : Tendsto (fun e => g • e) (cusp c) (cusp c) := by
    conv_rhs => rw [← hgc, ← T.map_smul_cusp g c]
    exact tendsto_map
  have h2 : Tendsto (fun e => g • Φ e) (cusp c) (cusp (g • d)) := by
    rw [← T.map_smul_cusp g d]
    exact tendsto_map.comp hd
  have h3 : Tendsto (fun e => g • Φ e) (cusp c) (cusp d) := (hd.comp h1).congr fun e => hΦ g e
  have hgd : g • d = d := by
    by_contra hne'
    exact h2.not_tendsto (T.disjoint_cusp _ _ hne') h3
  exact hg (T.eq_one_of_smul_eq g c d hne hgc hgd)

/-- **An equivariant homeomorphism of the universal cover that keeps the cusps covers a
homeomorphism isotopic to the identity.** -/
theorem isotopicB_refl_of_lift [T2Space S] (T : IdealTriangulation G p cusp ι) (h : S ≃ₜ S)
    (Φ : E ≃ₜ E) (hh : ∀ e, h (p e) = p (Φ e)) (hcusp : ∀ c, Tendsto Φ (cusp c) (cusp c)) :
    (Homeomorph.refl S).IsotopicB h := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  have hπ : IsCornerMap G T.label T₀.side π := ⟨h1, h2, h3, h4⟩
  have hL : HasFaceLifts p cusp T.label T₀ π := h5
  set T₁ : Surface.IdealTriangulation S (Fin n) ι :=
    { T₀ with toHomeomorph := T₀.toHomeomorph.trans h } with hT₁
  have hface : ∀ f z, T₁.faceMap f z = h (T₀.faceMap f z) := fun f z => rfl
  have hL₁ : HasFaceLifts p cusp T.label T₁ π := by
    intro v x y hc
    obtain ⟨L, hLc, hLp, a, b, c⟩ := hL v x y hc
    exact ⟨Φ ∘ L, Φ.continuous.comp hLc, fun z => by rw [hface, ← hLp, hh]; rfl,
      (hcusp v).comp a, (hcusp x).comp b, (hcusp y).comp c⟩
  obtain ⟨φ, r, k, hφ, -, hk, -, hψ⟩ :=
    exists_homeomorph_faceMap_of_label_eq_map (T₀' := T₁) T.isQuotientCoveringMap T.disjoint_cusp
      T.map_smul_cusp (fun l a b c => T.exists_le_cusp l a c b) ⟨T.label_smul, T.exists_smul_eq,
      T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses, T.exists_crosses, T.exists_three⟩
      hπ hπ hL hL₁
      (Equiv.refl ι) (fun s => by simp)
  have hfr : ∀ f, φ f = f ∧ r f = 0 := by
    intro f
    obtain ⟨v, x, y, hc, e⟩ := hπ.surj (f, 0)
    have := hφ v x y hc
    rw [e] at this
    simp only [Prod.mk.injEq, zero_add] at this
    exact ⟨this.1.symm, this.2.symm⟩
  choose ψ hψk hψs using hψ
  have hside : ∀ (f : Fin n) (j : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) j = 0 →
      ((ψ f x : idealTriangle) : Fin 3 → ℝ) j = 0 := by
    intro f j x hx
    have := hψs f j x hx
    rwa [(hfr f).2, add_zero] at this
  have hiso : (Homeomorph.refl S).IsotopicB (k.trans h.symm) :=
    T₀.isotopicB_refl_of_faceMap_comm _ ψ
      (fun f x => h.injective (by
        rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hψk, (hfr f).1, hface]))
      hside (fun f j => FaceIsotopy.tendsto_coord_of_side (ψ f) (hside f) j)
  have e1 : ((k.trans h.symm).trans h) = k := Homeomorph.ext fun s => by simp
  have := hiso.trans_homeomorph (Homeomorph.IsotopicB.refl h)
  have e2 : (Homeomorph.refl S).trans h = h := Homeomorph.ext fun s => rfl
  rw [e2, e1] at this
  exact hk.trans this.symm

/-- **Equivariant homeomorphisms of the cover of a punctured surface cover homeomorphisms
isotopic to the identity.**  When every cusp is fixed by a deck transformation other than the
identity, it is enough that the lift commutes with the deck group. -/
theorem isotopicB_refl_of_commute [T2Space S] (T : IdealTriangulation G p cusp ι)
    (hfix : ∀ c : C, ∃ g : G, g ≠ 1 ∧ g • c = c) (h : S ≃ₜ S) (Φ : E ≃ₜ E)
    (hh : ∀ e, h (p e) = p (Φ e)) (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) :
    (Homeomorph.refl S).IsotopicB h :=
  T.isotopicB_refl_of_lift h Φ hh fun c => by
    obtain ⟨g, hg, hgc⟩ := hfix c
    exact T.tendsto_cusp_of_smul_eq h Φ hh hΦ hg hgc

/-- **Two identifications of the cover with one space differ by an isotopy.**  Let `Θ` and `Θ'`
identify `E` with a space `X`, both carrying the action of every deck transformation to one map
`ρ g` of `X`, and let `q = p ∘ Θ⁻¹`, `q' = p ∘ Θ'⁻¹`.  When every cusp is fixed by a deck
transformation other than the identity there is a homeomorphism `h` of `S` isotopic to the
identity with `h ∘ q = q'`. -/
theorem exists_isotopicB_comp_eq [T2Space S] (T : IdealTriangulation G p cusp ι)
    (hfix : ∀ c : C, ∃ g : G, g ≠ 1 ∧ g • c = c) {X : Type*} [TopologicalSpace X]
    (Θ Θ' : X ≃ₜ E) (ρ : G → X → X) (hΘ : ∀ g x, Θ (ρ g x) = g • Θ x)
    (hΘ' : ∀ g x, Θ' (ρ g x) = g • Θ' x) :
    ∃ h : S ≃ₜ S, (Homeomorph.refl S).IsotopicB h ∧ ∀ x, h (p (Θ x)) = p (Θ' x) := by
  have hΦ : ∀ (g : G) (e : E), (Θ.symm.trans Θ') (g • e) = g • (Θ.symm.trans Θ') e := by
    intro g e
    have h1 : Θ.symm (g • e) = ρ g (Θ.symm e) := Θ.injective (by
      rw [hΘ, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
    simp only [Homeomorph.trans_apply]
    rw [h1, hΘ']
  obtain ⟨h, hh⟩ := exists_homeomorph_comp_eq T.isQuotientCoveringMap _ hΦ
  exact ⟨h, T.isotopicB_refl_of_commute hfix h _ hh hΦ, fun x => by
    rw [hh]; simp⟩

end IdealTriangulation

end FareySet
