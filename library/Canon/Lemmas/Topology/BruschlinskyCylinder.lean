import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# The Bruschlinsky group of a disjoint union of circles and of a cylinder over it

The classes of maps to the circle (`Bruschlinsky.H1`) of a space that is covered bijectively by
finitely many circles are the families of integers, one degree for each circle.  A space that
is a product of such a space with the unit interval has the same classes, and so behaves as a
surface (`Bruschlinsky.IsSurface`) whose boundary consists of the circles at the two ends, with
no class of degree zero along them: a cylinder has genus zero.

## Main results

* `Bruschlinsky.exists_continuousMap_of_bijective`: a family of maps on the circles is a
  continuous map on their union.
* `Bruschlinsky.exists_degree_eq_of_bijective`,
  `Bruschlinsky.eq_zero_of_degree_eq_zero_of_bijective`: on a union of circles every family of
  degrees occurs, for exactly one class.
* `Bruschlinsky.bijective_pullback_of_homeomorph_prod`: the inclusion of a slice of a product
  with the unit interval induces a bijection on classes.
* `Bruschlinsky.isSurface_of_bijective_pullback`: a space with the classes of a union of
  circles, with these circles as incoming and as outgoing boundary, is a surface without
  classes of degree zero along the boundary.
-/

open Topology unitInterval

namespace Bruschlinsky

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space covered bijectively by finitely many circles is their disjoint union: a family of
continuous maps on the circles is a continuous map on the space. -/
theorem exists_continuousMap_of_bijective {E Z : Type*} [Finite E] [T2Space X]
    [TopologicalSpace Z] (c : E → C(Circle, X))
    (hc : Function.Bijective fun p : E × Circle => c p.1 p.2) (g : E → C(Circle, Z)) :
    ∃ G : C(X, Z), ∀ e z, G (c e z) = g e z := by
  let φ : (Σ _ : E, Circle) → X := fun p => c p.1 p.2
  have hφ : Continuous φ := continuous_sigma fun e => (c e).continuous
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨e, z⟩ ⟨e', z'⟩ h
      have := hc.1 (a₁ := (e, z)) (a₂ := (e', z')) h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · intro x
      obtain ⟨⟨e, z⟩, h⟩ := hc.2 x
      exact ⟨⟨e, z⟩, h⟩
  let Φ : (Σ _ : E, Circle) ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij) hφ
  refine ⟨⟨fun x => g (Φ.symm x).1 (Φ.symm x).2, ?_⟩, fun e z => ?_⟩
  · have h1 : Continuous fun p : Σ _ : E, Circle => g p.1 p.2 :=
      continuous_sigma fun e => (g e).continuous
    exact h1.comp Φ.symm.continuous
  · have h2 : Φ.symm (c e z) = ⟨e, z⟩ := Φ.symm_apply_eq.2 rfl
    simp [h2]

/-- (T2a) On a space which is a disjoint union of finitely many circles, every family of
integers is the family of degrees of a class. -/
theorem exists_degree_eq_of_bijective {E : Type*} [Finite E] [T2Space X] (c : E → C(Circle, X))
    (hc : Function.Bijective fun p : E × Circle => c p.1 p.2) (d : E → ℤ) :
    ∃ α : H1 X, ∀ e, degree (c e) α = d e := by
  obtain ⟨G, hG⟩ := exists_continuousMap_of_bijective c hc
    fun e => (⟨fun z : Circle => z ^ d e, continuous_zpow (d e)⟩ : C(Circle, Circle))
  refine ⟨cls G, fun e => ?_⟩
  rw [degree_cls]
  have h : G.comp (c e) = ⟨fun z : Circle => z ^ d e, continuous_zpow (d e)⟩ := by
    ext z
    simp [hG]
  rw [h, Circle.degree_zpow]

/-- (T2b) On a space which is a disjoint union of finitely many circles, a class with degree
zero along all the circles is zero. -/
theorem eq_zero_of_degree_eq_zero_of_bijective {E : Type*} [Finite E] [T2Space X]
    (c : E → C(Circle, X)) (hc : Function.Bijective fun p : E × Circle => c p.1 p.2) (α : H1 X)
    (hα : ∀ e, degree (c e) α = 0) : α = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  have h : ∀ e, IsNull (u.comp (c e)) := fun e => isNull_iff_degree_eq_zero.2 (hα e)
  choose F hF using h
  obtain ⟨G, hG⟩ := exists_continuousMap_of_bijective c hc F
  refine cls_eq_zero_iff.2 ⟨G, fun x => ?_⟩
  obtain ⟨⟨e, z⟩, rfl⟩ := hc.2 x
  simpa [hG] using hF e z

/-- (T3) The pullback along the inclusion of the bottom of a cylinder is bijective. -/
theorem bijective_pullback_of_homeomorph_prod (e : Y ≃ₜ unitInterval × X) (s : C(X, Y))
    (t₀ : unitInterval) (hs : ∀ x, e (s x) = (t₀, x)) : Function.Bijective (pullback s) := by
  let r : C(Y, X) := ⟨fun y => (e y).2, by fun_prop⟩
  let p : C(Y, unitInterval) := ⟨fun y => (e y).1, by fun_prop⟩
  have hrs : r.comp s = ContinuousMap.id X := by
    ext x
    simp [r, hs]
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hp : (ContinuousMap.const Y t₀).Homotopic p := by
    obtain ⟨x₀, hx₀⟩ := id_nullhomotopic unitInterval
    have h1 := hx₀.comp (ContinuousMap.Homotopic.refl p)
    have h2 := hx₀.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const Y t₀))
    exact h2.trans h1.symm
  have hsr : (s.comp r).Homotopic (ContinuousMap.id Y) := by
    have h3 : ((ContinuousMap.const Y t₀).prodMk r).Homotopic (p.prodMk r) := by
      obtain ⟨H⟩ := hp
      exact ⟨H.prod (ContinuousMap.Homotopy.refl r)⟩
    have h4 := (ContinuousMap.Homotopic.refl (e.symm : C(unitInterval × X, Y))).comp h3
    have e1 : (e.symm : C(unitInterval × X, Y)).comp ((ContinuousMap.const Y t₀).prodMk r) =
        s.comp r := by
      ext y
      exact e.symm_apply_eq.2 (hs _).symm
    have e2 : (e.symm : C(unitInterval × X, Y)).comp (p.prodMk r) = ContinuousMap.id Y := by
      ext y
      simp [p, r]
    rwa [e1, e2] at h4
  constructor
  · intro a b hab
    have ha := pullback_eq_of_homotopic hsr a
    have hb := pullback_eq_of_homotopic hsr b
    rw [pullback_comp, pullback_id] at ha hb
    rw [← ha, ← hb, hab]
  · intro b
    refine ⟨pullback r b, ?_⟩
    rw [← pullback_comp, hrs, pullback_id]

/-- (T4) A space which retracts by deformation onto a disjoint union of circles behaves as the
cylinder over it: the surface whose incoming circles are the circles `γ i`, whose outgoing
circles are the circles `γ' (t i)`, and which has no class with degree zero along them. -/
theorem isSurface_of_bijective_pullback {E E' V : Type*} [Fintype E] [Fintype E'] [DecidableEq V]
    [T2Space X] (c : E → C(Circle, X)) (hc : Function.Bijective fun p : E × Circle => c p.1 p.2)
    (s : C(X, Y)) (hs : Function.Bijective (pullback s)) {κ : Y → V} (hκ : IsComponentMap κ)
    (γ : E → C(Circle, Y)) (γ' : E' → C(Circle, Y)) (t : E ≃ E')
    (hγ : ∀ i α, degree (γ i) α = degree (c i) (pullback s α))
    (hγ' : ∀ i α, degree (γ' (t i)) α = degree (c i) (pullback s α))
    (hlab : ∀ i, κ (γ' (t i) 1) = κ (γ i 1))
    (hinj : Function.Injective fun i => κ (γ i 1)) :
    IsSurface κ (Sum.elim γ γ') (Sum.elim (fun _ => 1) fun _ => -1) ∧
      kernel (Sum.elim γ γ') = ⊥ := by
  have hker : kernel (Sum.elim γ γ') = ⊥ := by
    rw [eq_bot_iff]
    intro α hα
    rw [mem_kernel] at hα
    have h0 : pullback s α = 0 :=
      eq_zero_of_degree_eq_zero_of_bijective c hc _ fun i => by
        rw [← hγ i α]
        exact hα (Sum.inl i)
    exact (map_eq_zero_iff _ hs.1).1 h0
  refine ⟨⟨hκ, fun d => ?_, ?_⟩, hker⟩
  · have key : ∀ v, ∑ i with κ (Sum.elim γ γ' i 1) = v,
        Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) i * d i =
          ∑ i with κ (γ i 1) = v, (d (Sum.inl i) - d (Sum.inr (t i))) := by
      intro v
      rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter,
        ← Equiv.sum_comp t fun j => if κ (Sum.elim γ γ' (Sum.inr j) 1) = v then
          Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) (Sum.inr j) * d (Sum.inr j) else 0,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, hlab]
      split_ifs <;> ring
    constructor
    · rintro ⟨α, hα⟩ v
      rw [key]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hα (Sum.inl i), ← hα (Sum.inr (t i))]
      simp [hγ, hγ']
    · intro h
      have hd : ∀ i, d (Sum.inl i) = d (Sum.inr (t i)) := by
        intro i
        have h1 := h (κ (γ i 1))
        rw [key, Finset.sum_eq_single_of_mem i (by simp) (fun j hj hji => ?_)] at h1
        · exact sub_eq_zero.1 h1
        · exact absurd (hinj (by simpa using hj)) hji
      obtain ⟨β, hβ⟩ := exists_degree_eq_of_bijective c hc fun i => d (Sum.inl i)
      obtain ⟨α, rfl⟩ := hs.2 β
      refine ⟨α, ?_⟩
      rintro (i | j)
      · simp [hγ, hβ]
      · obtain ⟨i, rfl⟩ := t.surjective j
        simp [hγ', hβ, hd]
  · rw [hker]
    infer_instance

end Bruschlinsky
