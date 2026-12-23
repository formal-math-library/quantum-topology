/-
The characters of classes of discs and triangles given by maps of the surface to the circle.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.EdgeCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.EdgeWindings

/-!
# The character of a map to the circle

A map `W` of the surface to the circle makes a character of classes, in which the edges on some
families of circles count: the lower ones.  It is trivial on discs and triangles whose edges all
count, and on a periodic disc it is the parity of the winding of `W` along the lower boundary.  So
two maps with equal windings modulo two along the loops that the lower and the upper circles have in
common give characters that differ by signs of the corners only.

## Main definitions

* `RefinedNotions.SignedNaturality.classTwist`: the character.
* `RefinedNotions.SignedNaturality.joinedPoints`: common points with a class of discs between them.

## Main results

* `RefinedNotions.SignedNaturality.exists_winding_disc_over`: discs over each other.
* `RefinedNotions.SignedNaturality.exists_winding_disc`,
  `RefinedNotions.SignedNaturality.exists_winding_triangle`: classes with the same corners.
* `RefinedNotions.SignedNaturality.exists_disc_classTwist_eq`: maps with equal windings modulo two, on
  discs.
* `RefinedNotions.SignedNaturality.triangle_classTwist_mul_eq_upper`,
  `RefinedNotions.SignedNaturality.ClassCharacter.triangle_eq_of_joined`: the same on triangles.
-/

open Set Metric HeegaardFloer FloerAnalysis Bruschlinsky
open FloerAnalysis.Degeneration (Gen Cls)

noncomputable section

namespace RefinedNotions.SignedNaturality

open EdgeSigns

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b c : Fin d → Circle → S} {W W' : C(S, Circle)}
  {A B : Set (Fin d → Circle → S)}

/-- The *character of a map* `W` to the circle: the edges on the families in `A` count. -/
def classTwist (W : C(S, Circle)) (A : Set (Fin d → Circle → S)) : ClassCharacter S d :=
  edgeCharacter (edgeMap W A)

/-! ### Edges that count -/

/-- The character is trivial on discs of which both edges count, or none. -/
theorem disc_classTwist_eq_one {x x' : Gen a b} (h : a ∈ A ↔ b ∈ A) (φ : Cls a b x x') :
    (classTwist W A).disc φ = 1 := by
  by_cases ha : a ∈ A
  · obtain ⟨u, hu⟩ := φ
    obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u)
    refine (congrArg₂ (· * ·) (edgeSign_edgeMap_of_mem (isEdge_disc true) ha hu hΘ)
      (edgeSign_edgeMap_of_mem (isEdge_disc false) (h.1 ha) hu hΘ)).trans ?_
    rw [arc_disc_start, arc_disc_stop]
    exact Int.units_mul_self _
  · exact (congrArg₂ (· * ·) (edgeSign_edgeMap_of_notMem (isEdge_disc true) ha φ)
      (edgeSign_edgeMap_of_notMem (isEdge_disc false) (mt h.2 ha) φ)).trans (one_mul 1)

/-- The character is trivial on triangles of which all edges count, or none. -/
theorem triangle_classTwist_eq_one {x : Gen a b} {y : Gen b c} {v : Gen a c} (h : a ∈ A ↔ b ∈ A)
    (h' : a ∈ A ↔ c ∈ A)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1) :
    (classTwist W A).triangle (x := x) (y := y) (v := v) ψ = 1 := by
  by_cases ha : a ∈ A
  · obtain ⟨u, hu⟩ := ψ
    obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u)
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (edgeSign_edgeMap_of_mem isEdge_triangle_right ha hu hΘ)
      (edgeSign_edgeMap_of_mem isEdge_triangle_lower (h.1 ha) hu hΘ))
      (edgeSign_edgeMap_of_mem isEdge_triangle_upper (h'.1 ha) hu hΘ)).trans ?_
    rw [arc_triangle_start, arc_triangle_middle, arc_triangle_stop]
    exact (by decide : ∀ p q r : ℤˣ, p * r * (p * q) * (q * r) = 1) _ _ _
  · exact (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (edgeSign_edgeMap_of_notMem isEdge_triangle_right ha ψ)
      (edgeSign_edgeMap_of_notMem isEdge_triangle_lower (mt h.2 ha) ψ))
      (edgeSign_edgeMap_of_notMem isEdge_triangle_upper (mt h'.2 ha) ψ)).trans (by simp)

/-- The character of a map for which no family counts changes no sign. -/
theorem SignRule.twist_classTwist_empty {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (σ : SignRule S d) (W : C(S, Circle)) :
    σ.twist (classTwist W ∅) = σ := by
  have h (a b : Fin d → Circle → S) : a ∈ (∅ : Set (Fin d → Circle → S)) ↔ b ∈ (∅ : Set _) :=
    iff_of_false (notMem_empty a) (notMem_empty b)
  cases σ
  simp only [SignRule.twist, SignRule.mk.injEq, true_and]
  constructor
  · funext a b P x x' t
    exact (congrArg (fun s : ℤˣ => (s : ℤ) * _) (disc_classTwist_eq_one (h a b) _)).trans
      (one_mul _)
  · funext a b c K x y v t
    exact (congrArg (fun s : ℤˣ => (s : ℤ) * _) (triangle_classTwist_eq_one (h a b) (h a c)
      _)).trans (one_mul _)

/-- Of the families that count only those of the disc matter. -/
theorem disc_classTwist_congr {x x' : Gen a b} (ha : a ∈ A ↔ a ∈ B) (hb : b ∈ A ↔ b ∈ B)
    (φ : Cls a b x x') : (classTwist W A).disc φ = (classTwist W B).disc φ :=
  congrArg₂ (discSign · · φ) (edgeMap_congr ha) (edgeMap_congr hb)

section Images

variable {S' : Type*} [TopologicalSpace S'] {d' : ℕ} {a' b' c' : Fin d' → Circle → S'}
  {V : C(S', Circle)} {B : Set (Fin d' → Circle → S')}
  {F : C(SymmetricProductSpace S d, SymmetricProductSpace S' d')}
  (hF : ∀ q, ClassExistence.productMap V (F q) = ClassExistence.productMap W q)
  (ha : a ∈ A ↔ a' ∈ B) (hb : b ∈ A ↔ b' ∈ B)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

include hF ha hb

/-- The sign of the image of a disc under a map of symmetric products. -/
theorem disc_classTwist_comp {x x' : Gen a b} {y y' : Gen a' b'}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 x'.1 u)
    (hu' : IsWhitneyDisk (torus (range ∘ a')) (torus (range ∘ b')) y.1 y'.1 (F.comp u)) :
    (classTwist V B).disc (x := y) (x' := y') (Quot.mk _ ⟨F.comp u, hu'⟩) =
      (classTwist W A).disc (x := x) (x' := x') (Quot.mk _ ⟨u, hu⟩) :=
  congrArg₂ (· * ·)
    (edgeSign_edgeMap_comp (isEdge_disc true) hF ha (isEdge_disc true) hu hu')
    (edgeSign_edgeMap_comp (isEdge_disc false) hF hb (isEdge_disc false) hu hu')

/-- The sign of the image of a triangle under a map of symmetric products. -/
theorem triangle_classTwist_comp (hc : c ∈ A ↔ c' ∈ B) {x : Gen a b} {y : Gen b c} {v : Gen a c}
    {x' : Gen a' b'} {y' : Gen b' c'} {v' : Gen a' c'}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x.1 y.1 v.1 u)
    (hu' : IsWhitneyTriangle (torus (range ∘ a')) (torus (range ∘ b')) (torus (range ∘ c'))
      x'.1 y'.1 v'.1 (F.comp u)) :
    (classTwist V B).triangle (x := x') (y := y') (v := v') (Quot.mk _ ⟨F.comp u, hu'⟩) =
      (classTwist W A).triangle (x := x) (y := y) (v := v) (Quot.mk _ ⟨u, hu⟩) :=
  congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (edgeSign_edgeMap_comp isEdge_triangle_right hF ha isEdge_triangle_right hu hu')
    (edgeSign_edgeMap_comp isEdge_triangle_lower hF hb isEdge_triangle_lower hu hu'))
    (edgeSign_edgeMap_comp isEdge_triangle_upper hF hc isEdge_triangle_upper hu hu')

end Images

/-! ### Classes with the same corners -/

section Windings

variable [T2Space S] [ChartedSpace ℂ S]

omit [T2Space S] [ChartedSpace ℂ S] in
theorem eq_of_forall_cls {l l' : H1 S →ₗ[ℤ] ℤ} (h : ∀ κ : H1 S, ∃ W, cls W = κ ∧
      (l (cls W) : ℝ) * (2 * Real.pi) = l' (cls W) * (2 * Real.pi)) :
    l = l' := by
  refine LinearMap.ext fun κ => ?_
  obtain ⟨W, rfl, h⟩ := h κ
  exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' h)

/-- Let the circles of two families lie over those of two others, and the ends of a disc over those
of another one.  For all maps to the circle over each other the signs of the two discs differ by the
parity of one winding that the two lower families have in common. -/
theorem exists_winding_disc_over {S' : Type*} [TopologicalSpace S'] [T2Space S'] [ChartedSpace ℂ S']
    {d' : ℕ} {a' b' : Fin d' → Circle → S'} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (ha' : CurveFamily.IsCurveFamily a')
    (hb' : CurveFamily.IsCurveFamily b') {i : S → S'} {j : Fin d → Fin d'}
    (hj : Function.Injective j) (hia : ∀ k θ, a' (j k) θ = i (a k θ))
    (hib : ∀ k θ, b' (j k) θ = i (b k θ))
    (h : ∀ κ : H1 S, ∃ W W', cls W = κ ∧ IsMapOver j a a' W W' ∧ IsMapOver j b b' W W')
    {x y : Gen a b} {x' y' : Gen a' b'}
    (hx : ∀ p ∈ SymmetricProductSpace.points x.1, i p ∈ SymmetricProductSpace.points x'.1)
    (hy : ∀ p ∈ SymmetricProductSpace.points y.1, i p ∈ SymmetricProductSpace.points y'.1)
    (φ : Cls a b x y) (φ' : Cls a' b' x' y') :
    ∃ l ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)), ∀ W W',
      IsMapOver j a a' W W' → IsMapOver j b b' W W' →
        ∀ (A : Set (Fin d → Circle → S)) (A' : Set (Fin d' → Circle → S')),
          a ∈ A → b ∉ A → a' ∈ A' → b' ∉ A' →
            (classTwist W' A').disc φ' = (l (cls W)).negOnePow * (classTwist W A).disc φ := by
  obtain ⟨u, hu⟩ := φ'
  obtain ⟨u₀, hu₀⟩ := φ
  obtain ⟨l, hl, e⟩ := IsEdge.exists_winding_over (isEdge_disc true) ha' hia (isEdge_disc true) ha
    hj hx hy hu hu₀
  obtain ⟨l', hl', e'⟩ := IsEdge.exists_winding_over (isEdge_disc false) hb' hib (isEdge_disc false)
    hb hj hx hy hu hu₀
  have hll : l = l' := eq_of_forall_cls fun κ => by
    obtain ⟨W, W', rfl, h, h'⟩ := h κ
    obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W').comp u)
    obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u₀)
    exact ⟨W, rfl, by rw [← e W W' h Θ Θ₀ hΘ hΘ₀, ← e' W W' h' Θ Θ₀ hΘ hΘ₀, arc_disc_start,
      arc_disc_stop]⟩
  refine ⟨l, ⟨hl, hll ▸ hl'⟩, fun W W' hW _ A A' hA hB hA' hB' => ?_⟩
  have h1 := edgeSign_edgeMap_eq (isEdge_disc true) hA hA' (isEdge_disc true) hu hu₀
    (hW.productMap_eq ha' hia hj x.2.1 x'.2.1 hx) (e W W' hW)
  have h2 := edgeSign_edgeMap_of_notMem (W := W)
    (isEdge_disc (Ta := torus (range ∘ a)) (x := x.1) (y := y.1) false) hB (Quot.mk _ ⟨u₀, hu₀⟩)
  have h2' := edgeSign_edgeMap_of_notMem (W := W')
    (isEdge_disc (Ta := torus (range ∘ a')) (x := x'.1) (y := y'.1) false) hB' (Quot.mk _ ⟨u, hu⟩)
  exact (congrArg₂ (· * ·) h1 h2').trans ((mul_assoc _ _ _).trans
    (congrArg (_ * ·) (congrArg (_ * ·) h2.symm)))

/-- Two classes of discs with the same ends differ by a winding that the two families of circles
have in common. -/
theorem exists_winding_disc (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    {x x' : Gen a b} (φ φ₀ : Cls a b x x') :
    ∃ l ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)),
      ∀ (W : C(S, Circle)) (A : Set (Fin d → Circle → S)), a ∈ A → b ∉ A →
        (classTwist W A).disc φ = (l (cls W)).negOnePow * (classTwist W A).disc φ₀ := by
  obtain ⟨l, hl, e⟩ := exists_winding_disc_over ha hb ha hb (i := id) Function.injective_id
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun κ => (cls_surjective κ).imp fun W hW => ⟨W, hW, isMapOver_id W, isMapOver_id W⟩)
    (fun _ => id) (fun _ => id) φ₀ φ
  exact ⟨l, hl, fun W A ha hb =>
    e W W (isMapOver_id W) (isMapOver_id W) A A ha hb ha hb⟩

/-- Two classes of triangles with the same corners differ by windings `l` and `l'` of the second and
third families of circles whose sum is one of the first family. -/
theorem exists_winding_triangle (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c) {x : Gen a b}
    {y : Gen b c} {v : Gen a c} (ψ ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x.1 y.1 v.1) :
    ∃ l ∈ windingSpan (range (range ∘ b)), ∃ l' ∈ windingSpan (range (range ∘ c)),
      l + l' ∈ windingSpan (range (range ∘ a)) ∧
        ∀ (W : C(S, Circle)) (A : Set (Fin d → Circle → S)), a ∈ A → c ∉ A →
          (b ∉ A → (classTwist W A).triangle (x := x) (y := y) (v := v) ψ =
            ((l + l') (cls W)).negOnePow *
              (classTwist W A).triangle (x := x) (y := y) (v := v) ψ₀) ∧
          (b ∈ A → (classTwist W A).triangle (x := x) (y := y) (v := v) ψ =
            (l' (cls W)).negOnePow *
              (classTwist W A).triangle (x := x) (y := y) (v := v) ψ₀) := by
  obtain ⟨u, hu⟩ := ψ
  obtain ⟨u₀, hu₀⟩ := ψ₀
  obtain ⟨k, hk, h⟩ := IsEdge.exists_winding isEdge_triangle_right ha hu hu₀
  obtain ⟨l, hl, h'⟩ := IsEdge.exists_winding isEdge_triangle_lower hb hu hu₀
  obtain ⟨l', hl', h''⟩ := IsEdge.exists_winding isEdge_triangle_upper hc hu hu₀
  obtain rfl : k = l + l' := eq_of_forall_cls fun κ => (cls_surjective κ).imp fun W hW => by
    obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u)
    obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u₀)
    refine ⟨hW, ?_⟩
    rw [LinearMap.add_apply, Int.cast_add, add_mul, ← h W Θ Θ₀ hΘ hΘ₀, ← h' W Θ Θ₀ hΘ hΘ₀,
      ← h'' W Θ Θ₀ hΘ hΘ₀, arc_triangle_start, arc_triangle_middle, arc_triangle_stop]
    ring
  refine ⟨l, hl, l', hl', hk, fun W A ha hc => ?_⟩
  have h1 := edgeSign_edgeMap_eq isEdge_triangle_right ha ha isEdge_triangle_right hu hu₀ rfl (h W)
  have h3 := edgeSign_edgeMap_of_notMem (W := W) (isEdge_triangle_upper (Ta := torus (range ∘ a))
    (Tb := torus (range ∘ b)) (x := x.1) (y := y.1) (v := v.1)) hc
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have h2 := edgeSign_edgeMap_of_notMem (W := W) (isEdge_triangle_lower
      (Ta := torus (range ∘ a)) (Tc := torus (range ∘ c)) (x := x.1) (y := y.1) (v := v.1)) hb
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 (h2 _)) (h3 _)).trans
      (.trans ?_ (congrArg (_ * ·) (congrArg₂ (· * ·) (congrArg (_ * ·) (h2 _)) (h3 _)).symm))
    rw [mul_one, mul_one, mul_one, mul_one]
  · have h2 :=
      edgeSign_edgeMap_eq isEdge_triangle_lower hb hb isEdge_triangle_lower hu hu₀ rfl (h' W)
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) (h3 _)).trans
      (.trans ?_ (congrArg (_ * ·) (congrArg (_ * ·) (h3 _)).symm))
    rw [mul_one, mul_one, LinearMap.add_apply, Int.negOnePow_add]
    exact (by decide : ∀ m n p q : ℤˣ, m * n * p * (m * q) = n * (p * q)) _ _ _ _

end Windings

/-! ### Characters that differ by signs of the corners -/

/-- Common points are *joined* when there is a class of discs from the one to the other. -/
def joinedPoints (a b : Fin d → Circle → S) : Setoid (Gen a b) where
  r x y := Nonempty (Cls a b x y)
  iseqv := ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (.refl _)⟩,
    fun {x y} ⟨φ⟩ =>
      ⟨(WhitneyPath.classEquiv y.2 x.2).symm (WhitneyPath.classEquiv x.2 y.2 φ).symm⟩,
    fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩

/-- Signs of classes of discs that multiply and are given by the ends are products of signs of the
ends. -/
theorem exists_sign_of_ends {ρ : ∀ {x x' : Gen a b}, Cls a b x x' → ℤˣ}
    (hρ : ∀ {x y z : Gen a b} (φ : Cls a b x y) (ψ : Cls a b y z),
      ρ (x := x) (x' := z) (juxtapose φ ψ) = ρ φ * ρ ψ)
    (h : ∀ {x x' : Gen a b} (φ φ' : Cls a b x x'), ρ φ = ρ φ') :
    ∃ ε : Gen a b → ℤˣ, ∀ {x x' : Gen a b} (φ : Cls a b x x'), ρ φ = ε x * ε x' := by
  let r := joinedPoints a b
  have key : ∀ {z z' x : Gen a b} (_ : z = z') (φ : Cls a b z x) (ψ : Cls a b z' x),
      ρ φ = ρ ψ := by
    rintro z _ x rfl φ ψ
    exact h φ ψ
  have out : ∀ x : Gen a b, Nonempty (Cls a b (Quotient.mk r x).out x) := Quotient.mk_out
  refine ⟨fun x => ρ (out x).some, fun {x x'} φ => ?_⟩
  have h' := key (congrArg Quotient.out (Quotient.sound (s := r) ⟨φ⟩).symm) (out x').some
    (juxtapose (out x).some φ)
  rw [hρ] at h'
  exact ((mul_self_mul _ _).symm.trans (congrArg (_ * ·) h'.symm))

/-- Two characters may differ by signs of the corners on discs, and on triangles with the same
corners by one sign.  Then up to signs of the corners they differ by one sign on all triangles whose
corners are joined by discs. -/
theorem ClassCharacter.triangle_eq_of_joined (χ χ' : ClassCharacter S d) {ε₁ : Gen a b → ℤˣ}
    {ε₂ : Gen b c → ℤˣ} {ε₃ : Gen a c → ℤˣ}
    (h₁ : ∀ {x x' : Gen a b} (φ : Cls a b x x'), χ.disc φ = ε₁ x * ε₁ x' * χ'.disc φ)
    (h₂ : ∀ {y y' : Gen b c} (φ : Cls b c y y'), χ.disc φ = ε₂ y * ε₂ y' * χ'.disc φ)
    (h₃ : ∀ {v v' : Gen a c} (φ : Cls a c v v'), χ.disc φ = ε₃ v * ε₃ v' * χ'.disc φ)
    {x x₀ : Gen a b} {y y₀ : Gen b c} {v v₀ : Gen a c}
    (h : ∀ ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x.1 y.1 v.1, χ.triangle (x := x) (y := y) (v := v) ψ *
          χ'.triangle (x := x) (y := y) (v := v) ψ =
        χ.triangle (x := x) (y := y) (v := v) ψ' * χ'.triangle (x := x) (y := y) (v := v) ψ')
    (α : Cls a b x x₀) (β : Cls b c y y₀) (γ : Cls a c v₀ v)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1)
    (ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x₀.1 y₀.1 v₀.1) :
    χ.triangle (x := x) (y := y) (v := v) ψ * χ'.triangle (x := x) (y := y) (v := v) ψ *
        (ε₁ x * ε₂ y * ε₃ v) =
      χ.triangle (x := x₀) (y := y₀) (v := v₀) ψ₀ * χ'.triangle (x := x₀) (y := y₀) (v := v₀) ψ₀ *
        (ε₁ x₀ * ε₂ y₀ * ε₃ v₀) := by
  have key : ∀ χ : ClassCharacter S d, χ.triangle (x := x) (y := y) (v := v)
      (spliceFirst α (spliceSecond β (spliceThird ψ₀ γ))) = χ.disc α * (χ.disc β *
        (χ.triangle (x := x₀) (y := y₀) (v := v₀) ψ₀ * χ.disc γ)) := fun χ => by
    rw [χ.triangle_first (x' := x₀), χ.triangle_second (y' := y₀), χ.triangle_third (v' := v₀)]
  rw [h ψ (spliceFirst α (spliceSecond β (spliceThird ψ₀ γ))), key, key, h₁, h₂, h₃]
  have alg : ∀ p p' q q' r r' e f g s s' : ℤˣ, p * p' * e * (q * q' * f * (s * (r' * r * g))) *
      (e * (f * (s' * g))) * (p * q * r) = s * s' * (p' * q' * r') :=
    fun _ _ _ _ _ _ _ _ _ _ _ => by simp only [mul_comm, mul_left_comm, mul_self_mul]
  exact alg _ _ _ _ _ _ _ _ _ _ _

/-! ### Maps with equal windings modulo two -/

variable [T2Space S] [ChartedSpace ℂ S]

theorem negOnePow_eq_of_modEq {m n : ℤ} (h : m ≡ n [ZMOD 2]) : m.negOnePow = n.negOnePow :=
  (Int.negOnePow_eq_iff _ _).2 (Int.even_sub.2 (by rw [Int.even_iff, Int.even_iff, h]))

/-- Two maps may have equal values modulo two on the windings that `a` and `b` have in common.  Then
their characters differ on the discs of `a` and `b` by signs of the ends. -/
theorem exists_disc_classTwist_eq (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b)
    (h : ∀ l ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)),
      l (cls W) ≡ l (cls W') [ZMOD 2]) (haA : a ∈ A) (hbA : b ∉ A) :
    ∃ ε : Gen a b → ℤˣ, ∀ {x x' : Gen a b} (φ : Cls a b x x'),
      (classTwist W A).disc φ = ε x * ε x' * (classTwist W' A).disc φ := by
  obtain ⟨ε, hε⟩ := exists_sign_of_ends (a := a) (b := b)
    (ρ := fun φ => (classTwist W A).disc φ * (classTwist W' A).disc φ)
    (fun {x y z} φ ψ => by
      rw [ClassCharacter.disc_juxtapose (y := y), ClassCharacter.disc_juxtapose (y := y)]
      exact mul_mul_mul_comm _ _ _ _)
    (fun {x x'} φ φ' => by
      obtain ⟨l, hl, e⟩ := exists_winding_disc ha hb φ φ'
      rw [e W A haA hbA, e W' A haA hbA, negOnePow_eq_of_modEq (h l hl), mul_mul_mul_comm,
        Int.units_mul_self, one_mul])
  exact ⟨ε, fun {x x'} φ => by rw [← hε φ, mul_assoc, Int.units_mul_self, mul_one]⟩

/-- Two maps may have equal values modulo two on the windings that `a` has in common with `b` and
`c`.  Then their characters differ by one sign on all triangles with the same corners of which the
edge on `a` counts. -/
theorem triangle_classTwist_mul_eq_upper (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (h : ∀ l ∈ windingSpan (range (range ∘ a)) ⊓
      (windingSpan (range (range ∘ b)) ⊔ windingSpan (range (range ∘ c))),
      l (cls W) ≡ l (cls W') [ZMOD 2]) (haA : a ∈ A) (hbA : b ∉ A) (hcA : c ∉ A) {x : Gen a b}
    {y : Gen b c} {v : Gen a c} (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x.1 y.1 v.1) :
    (classTwist W A).triangle (x := x) (y := y) (v := v) ψ *
        (classTwist W' A).triangle (x := x) (y := y) (v := v) ψ =
      (classTwist W A).triangle (x := x) (y := y) (v := v) ψ' *
        (classTwist W' A).triangle (x := x) (y := y) (v := v) ψ' := by
  obtain ⟨l, hl, l', hl', hm, e⟩ := exists_winding_triangle ha hb hc ψ ψ'
  rw [(e W A haA hcA).1 hbA, (e W' A haA hcA).1 hbA, negOnePow_eq_of_modEq
    (h (l + l') ⟨hm, Submodule.add_mem_sup hl hl'⟩), mul_mul_mul_comm, Int.units_mul_self, one_mul]

end RefinedNotions.SignedNaturality
