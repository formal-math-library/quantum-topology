import Canon.Lemmas.Supergeometry.TwistSheaf
import Canon.Lemmas.Supergeometry.TwistUnion

/-!
# The line of a twist on a disjoint union

The line of a twist on a disjoint union is the tensor product of the lines on the parts.

## Main results

* `Supermanifold.ModuleSheaf.Bilinear.isTensor_of_bases`: tensor products of families of rank one
  can be recognised on local bases.
* `Supermanifold.OddFamily.isTensor_of_isProduct`: the product of sections on disjoint unions is a
  tensor product.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

namespace ModuleSheaf

variable {V V' W : ModuleSheaf S}

theorem Bilinear.app_smul_smul (m : Bilinear V V' W) {U : Opens S.space} {x : V.sections U} {p : ℕ}
    (hx : V.HasDegree x p) (a b : S.functions U) (y : V'.sections U) : m.app U (a • x) (b • y) =
      (a * (evenPart b + oddComponent b * ((-1 : ℤ) ^ p : ℤ))) • m.app U x y := by
  rw [m.app_smul_left, m.app_smul_right, (hx : V.parity U x = _), map_zsmul, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul (S.functions U), smul_smul, ← add_smul, smul_smul]

/-- A bilinear map of families of rank one is a tensor product if the products of local bases are
bases. -/
theorem Bilinear.isTensor_of_bases (m : Bilinear V V' W) (h : ∀ s : S.space, ∃ (N : Opens S.space)
    (x : V.sections N) (y : V'.sections N) (p : ℕ), s ∈ N ∧ V.HasDegree x p ∧
      (V.IsBasis fun _ : Fin 1 => x) ∧ (V'.IsBasis fun _ : Fin 1 => y) ∧
        W.IsBasis fun _ : Fin 1 => m.app N x y) : m.IsTensor := fun W' b => by
  have key := ModuleSheaf.existsUnique_operator_of_frames (V := W) (W := W')
    (fun U z z' => ∃ x y, m.app U x y = z ∧ b.app U x y = z') ?_ ?_ fun s => ?_
  · obtain ⟨L, hL, hu⟩ := key
    refine ⟨L, fun U x y => hL _ _ _ ⟨x, y, rfl, rfl⟩, fun L' hL' => hu L' ?_⟩
    rintro U _ _ ⟨x, y, rfl, rfl⟩
    exact hL' U x y
  · rintro U U' h' _ _ ⟨x, y, rfl, rfl⟩
    exact ⟨_, _, m.natural h' x y, b.natural h' x y⟩
  · rintro U _ _ ⟨x, y, rfl, rfl⟩
    exact ⟨_, _, (m.app_parity U x y).symm, (b.app_parity U x y).symm⟩
  · obtain ⟨N, x, y, p, hs, hp, hx, hy, hxy⟩ := h s
    refine ⟨N, Fin 1, _, _, fun _ => b.app N x y, hs, hxy, fun _ => ⟨_, _, rfl, rfl⟩, ?_⟩
    rintro U hU a _ ⟨x', y', e, rfl⟩
    obtain ⟨c, rfl⟩ := hx.exists_eq_sum hU x'
    obtain ⟨d, rfl⟩ := hy.exists_eq_sum hU y'
    have hp' : V.HasDegree (V.restrict hU x) p := by
      rw [HasDegree, ← V.restrict_parity, (hp : V.parity N x = _), map_zsmul]
    simp only [Finset.univ_unique, Finset.sum_singleton] at e ⊢
    rw [m.app_smul_smul hp', m.natural] at e
    rw [b.app_smul_smul hp', b.natural]
    have := hxy.eq_of_sum_eq hU (a := fun _ => _) (b := a) (by simpa using e)
    exact congrArg (· • _) (by simpa using congrFun this default)

end ModuleSheaf

namespace OddFamily

variable {Y₁ Y₂ Y : OddFamily S} {i₁ : Isometry (.id S) Y₁ Y} {i₂ : Isometry (.id S) Y₂ Y}
  {U : Opens S.space} {n : ℤ} {k : ℕ} (hY : IsProperMap Y.proj.toContinuousMap)
  (hY₁ : IsProperMap Y₁.proj.toContinuousMap) (hY₂ : IsProperMap Y₂.proj.toContinuousMap)

open TwistSection

/-- The section with coefficient one in a frame with `k` lines has the parity of `n k`. -/
theorem hasDegree_of_coeff_eq_one {x : (Y.twistSheaf n hY).sections U} (φ : Y.Frame (S.sub U) k)
    (hφ : φ.base = S.incl U) {h : φ.IsOver U} (hx : (Y.twistEquiv n hY U x).coeff φ h = 1) :
    (Y.twistSheaf n hY).HasDegree x (n.natAbs * k) := by
  refine (Y.twistEquiv n hY U).injective ((bijective_coeff_sub n φ hφ h).1 ?_)
  rw [twistEquiv_parity, map_zsmul]
  let c : Y.TwistSection n U →+ (S.sub U).functions ⊤ :=
    ⟨⟨fun s => s.coeff φ h, rfl⟩, fun _ _ => rfl⟩
  refine Eq.trans ?_ (map_zsmul c ((-1) ^ (n.natAbs * k)) _).symm
  refine Eq.trans ?_ (congrArg (((-1) ^ (n.natAbs * k) : ℤ) • ·) hx).symm
  refine (congrArg (fun a => (-1) ^ (n.natAbs * k) * ((S.sub U).functions ⊤).parity a) hx).trans ?_
  simp

/-- The product of sections on a disjoint union is a tensor product. -/
theorem isTensor_of_isProduct
    {m : ModuleSheaf.Bilinear (Y₁.twistSheaf n hY₁) (Y₂.twistSheaf n hY₂) (Y.twistSheaf n hY)}
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (hm : ∀ U x y, IsProduct i₁ i₂ (Y₁.twistEquiv n hY₁ U x) (Y₂.twistEquiv n hY₂ U y)
      (Y.twistEquiv n hY U (m.app U x y))) : m.IsTensor :=
  m.isTensor_of_bases fun s => by
    obtain ⟨V₁, k₁, φ₁, hs₁, hφ₁⟩ := exists_frame hY₁ s
    obtain ⟨V, hV, hs, k₂, φ₂, e₂⟩ := exists_frame_of_mem hY₂ hs₁
    have e₁ : (φ₁.comp (S.inclusion hV)).base = S.incl V :=
      (congrArg (Hom.comp · _) hφ₁).trans (incl_comp_inclusion _)
    obtain ⟨φ, h₁, h₂⟩ := exists_union_frame h (φ₁.comp (S.inclusion hV)) φ₂ (e₁.trans e₂.symm)
    have e : φ.base = S.incl V := h₁.1.trans ((Hom.id_comp _).trans e₁)
    have hU₁ : (φ₁.comp (S.inclusion hV)).IsOver V := fun t _ => e₁ ▸ t.2
    have hU₂ : φ₂.IsOver V := fun t _ => e₂ ▸ t.2
    have hU : φ.IsOver V := fun t _ => e ▸ t.2
    obtain ⟨s₁, hs₁⟩ := (bijective_coeff_sub n _ e₁ hU₁).2 1
    obtain ⟨s₂, hs₂⟩ := (bijective_coeff_sub n φ₂ e₂ hU₂).2 1
    obtain ⟨x, rfl⟩ := (Y₁.twistEquiv n hY₁ V).surjective s₁
    obtain ⟨y, rfl⟩ := (Y₂.twistEquiv n hY₂ V).surjective s₂
    refine ⟨V, x, y, _, hs, hasDegree_of_coeff_eq_one hY₁ _ e₁ hs₁,
      isBasis_of_coeff_eq_one hY₁ _ e₁ hs₁, isBasis_of_coeff_eq_one hY₂ _ e₂ hs₂,
      isBasis_of_coeff_eq_one hY φ e (h := hU) ((hm V x y _ _ φ hU₁ hU₂ hU h₁ h₂).trans ?_)⟩
    refine (congrArg₂ (fun a b => a * ((S.sub V).functions ⊤).parity^[n.natAbs * k₁] b) hs₁
      hs₂).trans ((one_mul _).trans (Function.iterate_fixed (map_one _) _))

/-- The sheaf is free on a section with coefficient one in every frame. -/
theorem isFreeOn_of_coeff_eq_one {x : (Y.twistSheaf n hY).sections ⊤}
    (hx : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k),
      (Y.twistEquiv n hY ⊤ x).coeff φ = 1) : (Y.twistSheaf n hY).IsFreeOn x :=
  (IsGenerator.isBasis hY fun φ _ => (hx φ).symm ▸ isUnit_one).isFreeOn

end OddFamily

end Supermanifold

end
