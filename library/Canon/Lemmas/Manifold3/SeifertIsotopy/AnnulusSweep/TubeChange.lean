/-
The change between two tubes with a common core, on fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Manifold3.SeifertIsotopy.CommonCore
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusGroup
import Mathlib.RingTheory.FiniteType

/-!
# Tubes with a common core

Two open solid tori with one core differ, off the core and up to homotopy, by a self map of the
punctured solid torus that is bijective on fundamental groups and keeps, up to a homeomorphism of
the circle, the coordinate along the core.

## Main results

* `FundamentalGroup.bijective_map_of_homotopic_id`
* `Manifold3.SeifertIsotopy.injective_of_surjective_puncturedTorus`
* `Manifold3.SeifertIsotopy.exists_tubeChange`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace FundamentalGroup

/-- Homotopic maps are bijective on fundamental groups together. -/
theorem bijective_map_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (h : f.Homotopic f') {x : X} (hb : Bijective (map f x)) :
    Bijective (map f' x) := by
  obtain ⟨H⟩ := h
  rw [show (map f' x : FundamentalGroup X x → _) =
      (fundamentalGroupMulEquivOfPath (H.evalAt x)) ∘ map f x from
    funext fun g => map_eq_mulEquivOfPath_evalAt H x g]
  exact (fundamentalGroupMulEquivOfPath (H.evalAt x)).bijective.comp hb

/-- A map homotopic to the identity is bijective on fundamental groups. -/
theorem bijective_map_of_homotopic_id {X : Type*} [TopologicalSpace X] {f : C(X, X)}
    (h : f.Homotopic (ContinuousMap.id X)) (x : X) : Bijective (map f x) :=
  bijective_map_of_homotopic h.symm <| by
    rw [show (map (ContinuousMap.id X) x : FundamentalGroup X x → _) = id from
      funext fun p => map_id_apply x p]
    exact bijective_id

end FundamentalGroup

namespace Manifold3.SeifertIsotopy

open FundamentalGroup NormalSurfaces.SeifertClass

/-- The projection to the torus is bijective on fundamental groups. -/
theorem bijective_map_toTorus (a : puncturedTorus) :
    Bijective (FundamentalGroup.map toTorus a) := by
  have h := bijective_map_of_homotopic_id torusMap_comp_toTorus_homotopic a
  rw [show (FundamentalGroup.map (torusMap.comp toTorus) a : _ → _) =
    FundamentalGroup.map torusMap (toTorus a) ∘ FundamentalGroup.map toTorus a from
      funext fun p => map_comp_apply _ _ _ p] at h
  have h' := bijective_map_of_homotopic_id
    (f := toTorus.comp torusMap) (by rw [toTorus_comp_torusMap]) (toTorus a)
  rw [show (FundamentalGroup.map (toTorus.comp torusMap) (toTorus a) : _ → _) =
    FundamentalGroup.map toTorus _ ∘ FundamentalGroup.map torusMap (toTorus a) from
      funext fun p => map_comp_apply _ _ _ p] at h'
  refine ⟨h.1.of_comp, fun y => ?_⟩
  obtain ⟨w, hw⟩ := h.2 (FundamentalGroup.map torusMap _ y)
  exact ⟨w, h'.1.of_comp hw⟩

/-- Endomorphisms of the group of the punctured solid torus that are onto are injective. -/
theorem injective_of_surjective_puncturedTorus {a b : puncturedTorus}
    (f : FundamentalGroup puncturedTorus a →* FundamentalGroup puncturedTorus b)
    (hf : Surjective f) : Injective f := by
  let e : ∀ c : puncturedTorus, FundamentalGroup puncturedTorus c ≃*
      Multiplicative ℤ × Multiplicative ℤ := fun c =>
    (MulEquiv.ofBijective _ (bijective_map_toTorus c)).trans (torusEquiv _ _)
  let F : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ :=
    (e b).toMonoidHom.comp (f.comp (e a).symm.toMonoidHom)
  have hF : Injective F := by
    let L : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := AddMonoidHom.toIntLinearMap
      { toFun := fun v => ((F (.ofAdd v.1, .ofAdd v.2)).1.toAdd, (F (.ofAdd v.1, .ofAdd v.2)).2.toAdd)
        map_zero' := by
          rw [show ((Multiplicative.ofAdd (0 : ℤ × ℤ).1, Multiplicative.ofAdd (0 : ℤ × ℤ).2) :
            Multiplicative ℤ × Multiplicative ℤ) = 1 from rfl, map_one]
          rfl
        map_add' := fun v w => by
          rw [show ((Multiplicative.ofAdd (v + w).1, Multiplicative.ofAdd (v + w).2) :
            Multiplicative ℤ × Multiplicative ℤ) = (.ofAdd v.1, .ofAdd v.2) * (.ofAdd w.1, .ofAdd w.2)
            from rfl, map_mul]
          rfl }
    have hL : Surjective L := fun v => by
      obtain ⟨u, hu⟩ := ((e b).surjective.comp (hf.comp (e a).symm.surjective))
        (.ofAdd v.1, .ofAdd v.2)
      exact ⟨(u.1.toAdd, u.2.toAdd), congrArg (fun p => (p.1.toAdd, p.2.toAdd)) hu⟩
    have hi := OrzechProperty.injective_of_surjective_endomorphism L hL
    intro u w h
    have := @hi (u.1.toAdd, u.2.toAdd) (w.1.toAdd, w.2.toAdd)
      (congrArg (fun p => (p.1.toAdd, p.2.toAdd)) h)
    exact Prod.ext (congrArg (fun q : ℤ × ℤ => Multiplicative.ofAdd q.1) this)
      (congrArg (fun q : ℤ × ℤ => Multiplicative.ofAdd q.2) this)
  intro x y h
  refine (e a).injective (hF ?_)
  show e b (f ((e a).symm (e a x))) = e b (f ((e a).symm (e a y)))
  rw [(e a).symm_apply_apply, (e a).symm_apply_apply, h]

variable {X : Type*} [TopologicalSpace X] {e e' : ℂ × Circle → X} {K : Set X}

/-- The inclusion of a circle coordinate. -/
def coreCircle : C(Circle, ℂ × Circle) := ⟨fun v => (0, v), by fun_prop⟩

/-- The coordinate along the core. -/
def longitudeCoord : C(puncturedTorus, Circle) := ⟨fun a => a.1.2, by fun_prop⟩

/-- **The change of tubes.** -/
theorem exists_tubeChange (he : IsOpenEmbedding e) (he' : IsOpenEmbedding e')
    (hK : K = e '' {a | a.1 = 0}) (hK' : K = e' '' {a | a.1 = 0}) :
    ∃ (G : C(puncturedTorus, puncturedTorus)) (ψ : Circle ≃ₜ Circle),
      ((offCore he' hK').comp G).Homotopic (offCore he hK) ∧
      (∀ a, Bijective (FundamentalGroup.map G a)) ∧
      (longitudeCoord.comp G).Homotopic ((ψ : C(Circle, Circle)).comp longitudeCoord) := by
  have hcore : e' '' {a | a.1 = 0} = e '' {a | a.1 = 0} := hK'.symm.trans hK
  obtain ⟨s₀, hs₀, hback₀⟩ := exists_mapsTo_of_core he' he.isOpen_range
    (hcore.subset.trans (image_subset_range _ _))
  obtain ⟨s', hs', hs'1, hs'0⟩ : ∃ s' : ℝ, 0 < s' ∧ s' ≤ 1 ∧ s' ≤ s₀ :=
    ⟨min s₀ 1, lt_min hs₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨s, hs, hfwd⟩ := exists_mapsTo_of_core he (N := e' '' (ball (0 : ℂ) s' ×ˢ univ))
    (he'.isOpenMap _ (isOpen_ball.prod isOpen_univ))
    (hcore.symm.subset.trans (image_mono fun a ha => ⟨by simp [show a.1 = 0 from ha, hs'], trivial⟩))
  let E' := he'.isEmbedding.toHomeomorph
  let E := he.isEmbedding.toHomeomorph
  -- the change over the whole solid torus
  have hmem : ∀ a : ℂ × Circle, e (discMap 0 s a.1, a.2) ∈ range e' := fun a => by
    obtain ⟨b, -, hb⟩ := hfwd _ a.2 (mem_ball_zero_iff.1 (discMap_mem_ball 0 hs a.1))
    exact ⟨b, hb⟩
  let Gf : C(ℂ × Circle, ℂ × Circle) :=
    ⟨fun a => E'.symm ⟨_, hmem a⟩, E'.symm.continuous.comp ((he.continuous.comp
      (((isOpenEmbedding_discMap 0 hs).continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk
        _)⟩
  have hGf : ∀ a, e' (Gf a) = e (discMap 0 s a.1, a.2) := fun a =>
    congrArg Subtype.val (E'.apply_symm_apply ⟨_, hmem a⟩)
  have hGn : ∀ a, ‖(Gf a).1‖ < s' := fun a => by
    obtain ⟨b, ⟨hb, -⟩, hbe⟩ := hfwd _ a.2 (mem_ball_zero_iff.1 (discMap_mem_ball 0 hs a.1))
    rw [he'.injective ((hGf a).trans hbe.symm)]
    exact mem_ball_zero_iff.1 hb
  have hG0 : ∀ a, (Gf a).1 = 0 ↔ a.1 = 0 := fun a => by
    refine Iff.trans ?_ (?_ : discMap 0 s a.1 = 0 ↔ a.1 = 0)
    · constructor <;> intro h
      · obtain ⟨b, hb, hbe⟩ := hcore.subset ⟨Gf a, h, hGf a⟩
        rw [he.injective hbe] at hb
        exact hb
      · obtain ⟨b, hb, hbe⟩ := hcore.symm.subset ⟨(discMap 0 s a.1, a.2), h, rfl⟩
        rw [← hGf] at hbe
        rw [← he'.injective hbe]
        exact hb
    · exact ⟨fun h => (isOpenEmbedding_discMap 0 hs).injective (h.trans (discMap_zero 0 s).symm),
        fun h => by rw [h, discMap_zero]⟩
  let G : C(puncturedTorus, puncturedTorus) :=
    ⟨fun a => ⟨Gf a.1, fun h => a.2 ((hG0 _).1 h)⟩,
      (Gf.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the core circles
  let ψ : Circle ≃ Circle := Equiv.ofBijective (fun v => (Gf (0, v)).2) ⟨fun v w h => by
    have := congrArg e' (Prod.ext (((hG0 _).2 rfl).trans ((hG0 _).2 rfl).symm) h :
      Gf (0, v) = Gf (0, w))
    rw [hGf, hGf] at this
    exact congrArg Prod.snd (he.injective this), fun w => by
    obtain ⟨⟨z, v⟩, hz, hve⟩ := hcore.subset ⟨((0 : ℂ), w), rfl, rfl⟩
    obtain rfl : z = 0 := hz
    refine ⟨v, congrArg Prod.snd (he'.injective (?_ : e' (Gf (0, v)) = e' (0, w)))⟩
    rw [hGf, discMap_zero]
    exact hve⟩
  let ψh : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := ψ)
    (continuous_snd.comp (Gf.continuous.comp coreCircle.continuous))
  refine ⟨G, ψh, ?_, fun a => ?_, ?_⟩
  · rw [show (offCore he' hK').comp G = (offCore he hK).comp (shrinkTorus hs) from
      ContinuousMap.ext fun a => Subtype.ext (hGf a.1)]
    exact (ContinuousMap.Homotopic.refl (offCore he hK)).comp (shrinkTorus_homotopic hs)
  · -- a left inverse up to homotopy
    have hmem' : ∀ b : ℂ × Circle, ‖b.1‖ < s' → e' b ∈ range e := fun b hb =>
      hback₀ _ b.2 (hb.trans_le hs'0)
    let k : I → ℂ × Circle → ℝ := fun t b =>
      (1 - (t : ℝ)) + t * (s' * (√(1 + ‖b.1‖ ^ 2))⁻¹)
    have hk : ∀ t b, 0 < k t b ∧ k t b ≤ 1 := fun t b => by
      have h1 : 0 < s' * (√(1 + ‖b.1‖ ^ 2))⁻¹ := by positivity
      have h2 : s' * (√(1 + ‖b.1‖ ^ 2))⁻¹ ≤ 1 := mul_le_one₀ hs'1 (by positivity)
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖b.1‖])))
      rcases t.2.1.eq_or_lt with h | h
      · simp [k, ← h]
      · constructor <;> simp only [k] <;> nlinarith [t.2.2]
    have hn : ∀ (t : I) (a : puncturedTorus),
        ‖((k t (G a).1 : ℝ) : ℂ) * (G a).1.1‖ < s' := fun t a => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk _ _).1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk _ _).2).trans_lt (hGn a.1)
    have hkc : Continuous fun x : I × puncturedTorus => k x.1 (G x.2).1 := by
      simp only [k]
      have hr : Continuous fun x : I × puncturedTorus => (√(1 + ‖(G x.2).1.1‖ ^ 2))⁻¹ :=
        (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun x =>
          (Real.sqrt_pos.2 (by positivity)).ne'
      fun_prop
    let H : C(I × puncturedTorus, puncturedTorus) :=
      ⟨fun x => ⟨E.symm ⟨e' (((k x.1 (G x.2).1 : ℝ) : ℂ) * (G x.2).1.1, (G x.2).1.2),
          hmem' _ (hn x.1 x.2)⟩, fun h => by
        obtain ⟨b, hb, hbe⟩ := hcore.symm.subset ⟨_, h, rfl⟩
        rw [show e (E.symm _) = _ from congrArg Subtype.val (E.apply_symm_apply _)] at hbe
        rw [he'.injective hbe] at hb
        exact (G x.2).2 ((mul_eq_zero.1 hb).resolve_left
          (Complex.ofReal_ne_zero.2 (hk _ _).1.ne'))⟩,
        (E.symm.continuous.comp ((he'.continuous.comp
          (((Complex.continuous_ofReal.comp hkc).mul (by fun_prop)).prodMk (by fun_prop))).subtype_mk
            _)).subtype_mk _⟩
    let F : C(puncturedTorus, puncturedTorus) :=
      ⟨fun b => ⟨E.symm ⟨e' (discMap 0 s' b.1.1, b.1.2),
          hmem' _ (mem_ball_zero_iff.1 (discMap_mem_ball 0 hs' _))⟩, fun h => by
        obtain ⟨c, hc, hce⟩ := hcore.symm.subset ⟨_, h, rfl⟩
        rw [show e (E.symm _) = _ from congrArg Subtype.val (E.apply_symm_apply _)] at hce
        rw [he'.injective hce] at hc
        exact b.2 ((isOpenEmbedding_discMap 0 hs').injective (hc.trans (discMap_zero 0 s').symm))⟩,
        (E.symm.continuous.comp ((he'.continuous.comp (((isOpenEmbedding_discMap 0 hs').continuous.comp
          (by fun_prop)).prodMk (by fun_prop))).subtype_mk _)).subtype_mk _⟩
    have hFG : (F.comp G).Homotopic (shrinkTorus hs) := by
      refine ContinuousMap.Homotopic.symm ⟨{ toContinuousMap := H
                                             map_zero_left := fun a => Subtype.ext ?_
                                             map_one_left := fun a => Subtype.ext ?_ }⟩
      · refine he.injective ((congrArg Subtype.val (E.apply_symm_apply _)).trans ?_)
        simpa [k, G, shrinkTorus] using hGf a.1
      · refine congrArg E.symm (Subtype.ext (congrArg e' (Prod.ext ?_ rfl)))
        simp [k, discMap]
    have hb := bijective_map_of_homotopic_id (hFG.trans (shrinkTorus_homotopic hs)) a
    rw [show (FundamentalGroup.map (F.comp G) a : _ → _) =
      FundamentalGroup.map F (G a) ∘ FundamentalGroup.map G a from
        funext fun p => map_comp_apply _ _ _ p] at hb
    have hFi := injective_of_surjective_puncturedTorus _ hb.2.of_comp
    refine ⟨hb.1.of_comp, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hb.2 (FundamentalGroup.map F _ y)
    exact ⟨x, hFi hx⟩
  · exact ⟨{ toFun := fun x => (Gf (((1 - (x.1 : ℝ) : ℝ) : ℂ) * x.2.1.1, x.2.1.2)).2
             continuous_toFun := continuous_snd.comp (Gf.continuous.comp (by fun_prop))
             map_zero_left := fun a => by simp; rfl
             map_one_left := fun a => by simp; rfl }⟩

end Manifold3.SeifertIsotopy

end
