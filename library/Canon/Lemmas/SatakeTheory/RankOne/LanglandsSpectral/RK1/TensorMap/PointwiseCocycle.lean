import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.UnitDifference
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.UnitCocycle.Loop

/-!
# The cocycle comparing pointwise isomorphic maps to the classifying stack

Two morphisms of prestacks `F F'` to the classifying stack of `𝔾ₘ` with an isomorphism of their
values at each point of a class `P` give a unit at the target of each morphism into a point with
trivial value: the failure of the isomorphisms to be natural. It is multiplicative, it is one on
the monodromy of a loop, and where it is a coboundary the isomorphisms can be made natural.

## Main results

* `LanglandsSpectral.RK1.comparisonUnit_comp`,
  `LanglandsSpectral.RK1.comparisonUnit_eq_one_of_loop`.
* `LanglandsSpectral.RK1.exists_natural_of_coboundary`.
-/

universe u

open CategoryTheory DerivedGeometry
open SatakeTheory.RankOne.UnitCocycle (push push_push push_id)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : CommRingCat.{u}} {X : ClassicalPrestack k}
  {F F' : X.toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory}

/-- The algebras of a morphism of values are those of the morphism. -/
theorem baseOf_map (G : X.toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory) {p q : X.obj}
    (f : p ⟶ q) :
    (classifyingGm k).p.map (G.map f) =
      eqToHom (G.w_obj p) ≫ X.p.map f ≫ eqToHom (G.w_obj q).symm :=
  Functor.congr_hom G.w f

/-- A morphism over the identity goes to one. -/
theorem baseOf_map_vertical (G : X.toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory)
    {p : X.obj} {a : p ⟶ p} (ha : X.p.map a = 𝟙 _) :
    (classifyingGm k).p.map (G.map a) = 𝟙 _ := by
  rw [baseOf_map, ha]
  simp

variable {P : X.obj → Prop} (φ : ∀ p, P p → (F.obj p ⟶ F'.obj p))
  (hφ : ∀ p hp, (classifyingGm k).p.map (φ p hp) =
    eqToHom ((F.w_obj p).trans (F'.w_obj p).symm))

include hφ

/-- The two ways around the square of a morphism lie over one map of algebras. -/
theorem baseOf_square {p q : X.obj} (hp : P p) (hq : P q) (f : p ⟶ q) :
    (classifyingGm k).p.map (φ p hp ≫ F'.map f) =
      (classifyingGm k).p.map (F.map f ≫ φ q hq) := by
  rw [Functor.map_comp, Functor.map_comp, hφ p hp, hφ q hq, baseOf_map, baseOf_map]
  simp

/-- **The comparison unit** of a morphism into a point with trivial value. -/
def comparisonUnit {p q : X.obj} (hp : P p) (hq : P q) (htq : IsTrivialised (F'.obj q))
    (f : p ⟶ q) : ((classifyingGm k).p.obj (F'.obj q))ˣ :=
  unitDifference htq (φ p hp ≫ F'.map f) (F.map f ≫ φ q hq) (baseOf_square φ hφ hp hq f)

/-- **The comparison units form a cocycle.** -/
theorem comparisonUnit_comp {p q r : X.obj} (hp : P p) (hq : P q) (hr : P r)
    (htq : IsTrivialised (F'.obj q)) (htr : IsTrivialised (F'.obj r)) (f : p ⟶ q) (g : q ⟶ r) :
    comparisonUnit φ hφ hp hr htr (f ≫ g) =
      push (classifyingGm k).p (F'.map g) (comparisonUnit φ hφ hp hq htq f) *
        comparisonUnit φ hφ hq hr htr g := by
  have e₁ : (φ p hp ≫ F'.map f) ≫ F'.map g = φ p hp ≫ F'.map (f ≫ g) := by
    rw [Category.assoc, ← Functor.map_comp]
  have e₂ : F.map f ≫ F.map g ≫ φ r hr = F.map (f ≫ g) ≫ φ r hr := by
    rw [← Category.assoc, ← Functor.map_comp]
  have h₁ : (classifyingGm k).p.map ((φ p hp ≫ F'.map f) ≫ F'.map g) =
      (classifyingGm k).p.map ((F.map f ≫ φ q hq) ≫ F'.map g) := by
    rw [Functor.map_comp, baseOf_square φ hφ hp hq f, ← Functor.map_comp]
  have h₂ : (classifyingGm k).p.map ((F.map f ≫ φ q hq) ≫ F'.map g) =
      (classifyingGm k).p.map (F.map f ≫ F.map g ≫ φ r hr) := by
    rw [Category.assoc, Functor.map_comp, baseOf_square φ hφ hq hr g, ← Functor.map_comp]
  have h₂' : (classifyingGm k).p.map (F.map f ≫ φ q hq ≫ F'.map g) =
      (classifyingGm k).p.map (F.map f ≫ F.map g ≫ φ r hr) := by
    rw [← Category.assoc]; exact h₂
  rw [comparisonUnit, comparisonUnit, comparisonUnit,
    ← unitDifference_comp htq htr (F'.map g) _ _ (baseOf_square φ hφ hp hq f) h₁,
    ← unitDifference_precomp htr (F.map f) _ _ (baseOf_square φ hφ hq hr g) h₂']
  calc _ = unitDifference htr ((φ p hp ≫ F'.map f) ≫ F'.map g) (F.map f ≫ F.map g ≫ φ r hr)
        (h₁.trans h₂) := by simp only [e₁, e₂]
    _ = _ := by
      rw [unitDifference_trans htr _ _ _ h₁ h₂]
      simp only [Category.assoc]

/-- The comparison unit of an identity is one. -/
theorem comparisonUnit_id {p : X.obj} (hp : P p) (htp : IsTrivialised (F'.obj p)) :
    comparisonUnit φ hφ hp hp htp (𝟙 p) = 1 := by
  have h := comparisonUnit_comp φ hφ hp hp hp htp htp (𝟙 p) (𝟙 p)
  rw [push_id (by rw [F'.map_id, CategoryTheory.Functor.map_id])] at h
  simp only [Category.comp_id] at h
  exact left_eq_mul.1 h

/-- **The comparison unit of the monodromy of a loop is one**: two retractions of `i : p ⟶ p₁`
along which a morphism into `p₁` has composites differing by `a`, the units of the algebra of
`p₁` coming from that of `p`. -/
theorem comparisonUnit_eq_one_of_loop {p p₁ p' : X.obj} (hp : P p) (hp₁ : P p₁) (hp' : P p')
    (htp : IsTrivialised (F'.obj p)) {a : p ⟶ p} (ha : X.p.map a = 𝟙 _) {i : p ⟶ p₁}
    {e₀ e₁ : p₁ ⟶ p} (h₀ : i ≫ e₀ = 𝟙 p) (h₁ : i ≫ e₁ = 𝟙 p)
    (hunit : ∀ U : ((classifyingGm k).p.obj (F'.obj p₁))ˣ,
      ∃ V, push (classifyingGm k).p (F'.map i) V = U)
    {h : p' ⟶ p₁} (hh : h ≫ e₁ = (h ≫ e₀) ≫ a) :
    comparisonUnit φ hφ hp hp htp a = 1 := by
  have htp₁ : IsTrivialised (F'.obj p₁) := htp.of_hom (F'.map i)
  obtain ⟨V, hV⟩ := hunit (comparisonUnit φ hφ hp' hp₁ htp₁ h *
    (comparisonUnit φ hφ hp hp₁ htp₁ i)⁻¹)
  have key : ∀ e : p₁ ⟶ p, i ≫ e = 𝟙 p → comparisonUnit φ hφ hp' hp htp (h ≫ e) = V := by
    intro e he
    have hce : comparisonUnit φ hφ hp₁ hp htp e =
        (push (classifyingGm k).p (F'.map e) (comparisonUnit φ hφ hp hp₁ htp₁ i))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_comm, ← comparisonUnit_comp φ hφ hp hp₁ hp htp₁ htp i e]
      simp only [he]
      exact comparisonUnit_id φ hφ hp htp
    rw [comparisonUnit_comp φ hφ hp' hp₁ hp htp₁ htp h e, hce, ← map_inv, ← map_mul, ← hV,
      push_push, ← Functor.map_comp, he]
    exact push_id (by rw [F'.map_id, CategoryTheory.Functor.map_id]) V
  have e := congrArg (fun g => comparisonUnit φ hφ hp' hp htp g) hh
  simp only [key _ h₁, comparisonUnit_comp φ hφ hp' hp hp htp htp (h ≫ e₀) a, key _ h₀,
    push_id (baseOf_map_vertical F' ha)] at e
  exact left_eq_mul.1 e

/-- **Where the comparison units are a coboundary the isomorphisms can be made natural**, on any
class of points inside that of the isomorphisms. -/
theorem exists_natural_of_coboundary {Q : X.obj → Prop} (hQ : ∀ p, Q p → P p)
    (ht : ∀ p, Q p → IsTrivialised (F'.obj p))
    (u : ∀ p, Q p → ((classifyingGm k).p.obj (F'.obj p))ˣ)
    (hu : ∀ {p q : X.obj} (hp : Q p) (hq : Q q) (f : p ⟶ q),
      comparisonUnit φ hφ (hQ p hp) (hQ q hq) (ht q hq) f =
        (push (classifyingGm k).p (F'.map f) (u p hp))⁻¹ * u q hq) :
    ∃ η : ∀ p, Q p → (F.obj p ⟶ F'.obj p),
      (∀ p hp, (classifyingGm k).p.map (η p hp) =
        eqToHom ((F.w_obj p).trans (F'.w_obj p).symm)) ∧
      ∀ {p q : X.obj} (hp : Q p) (hq : Q q) (f : p ⟶ q),
        F.map f ≫ η q hq = η p hp ≫ F'.map f := by
  choose η hη hd using fun p hp =>
    exists_unitDifference_eq (ht p hp) (φ p (hQ p hp)) (u p hp)⁻¹
  have hb : ∀ p hp, (classifyingGm k).p.map (η p hp) =
      eqToHom ((F.w_obj p).trans (F'.w_obj p).symm) := fun p hp =>
    (hη p hp).symm.trans (hφ p (hQ p hp))
  refine ⟨η, hb, fun {p q} hp hq f => (eq_of_unitDifference_eq_one (ht q hq) (η p hp ≫ F'.map f)
    (F.map f ≫ η q hq) (baseOf_square η hb hp hq f) ?_).symm⟩
  have hs := baseOf_square φ hφ (hQ p hp) (hQ q hq) f
  have hpre : (classifyingGm k).p.map (F.map f ≫ φ q (hQ q hq)) =
      (classifyingGm k).p.map (F.map f ≫ η q hq) := by
    rw [Functor.map_comp, Functor.map_comp, hη q hq]
  have hpost : (classifyingGm k).p.map (φ p (hQ p hp) ≫ F'.map f) =
      (classifyingGm k).p.map (η p hp ≫ F'.map f) := by
    rw [Functor.map_comp, Functor.map_comp, hη p hp]
  have h₁ := unitDifference_trans (ht q hq) (φ p (hQ p hp) ≫ F'.map f) (F.map f ≫ φ q (hQ q hq))
    (F.map f ≫ η q hq) hs hpre
  have h₂ := unitDifference_trans (ht q hq) (φ p (hQ p hp) ≫ F'.map f) (η p hp ≫ F'.map f)
    (F.map f ≫ η q hq) hpost (baseOf_square η hb hp hq f)
  rw [unitDifference_precomp (ht q hq) (F.map f) _ _ (hη q hq) hpre, hd q hq,
    show unitDifference (ht q hq) (φ p (hQ p hp) ≫ F'.map f) (F.map f ≫ φ q (hQ q hq)) hs = _
      from hu hp hq f,
    mul_inv_cancel_right] at h₁
  rw [unitDifference_comp (ht p hp) (ht q hq) (F'.map f) _ _ (hη p hp) hpost, hd p hp,
    map_inv] at h₂
  exact mul_right_injective _ ((h₂.symm.trans h₁).trans (mul_one _).symm)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
