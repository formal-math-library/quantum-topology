/-
Part of the Canon library: the extension of a knot invariant to singular knots.
-/
import Canon.Vassiliev.SkeinExtension
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Lemmas.Vassiliev.PositiveFace
import Canon.Lemmas.Vassiliev.SingularCriterion
import Canon.Lemmas.Vassiliev.TrefoilCrossing
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Knot.SingularLinkMarking

/-!
# The extension of a knot invariant to singular knots

The facts about `Vassiliev.skeinExtension` that are used to build on it.

* `Vassiliev.skeinExtension_eq_sum`: the value is the alternating sum over every positive
  complete resolution.
* `Vassiliev.skeinExtension_ofLink`: on knots the extension is the invariant.
* `Vassiliev.skeinExtension_eq_sub`: the Vassiliev skein relation.
* `Vassiliev.exists_skeinExtension_eq_sub`: every singular knot with `k + 1` double points has a
  positive and a negative resolution of a double point, singular knots with `k` double points.
* `Vassiliev.map_skeinExtension`: homomorphisms of the groups of values.
* `Vassiliev.isVassilievOfOrderLE_iff_skeinExtension`: the invariants of order at most `d` are
  those whose extension vanishes on the singular knots with more than `d` double points.
* `Vassiliev.skeinExtension_eq_of_chordDiagram_eq`: the extension of an invariant of order at
  most `d` takes the same value on two singular knots with `d` double points and the same chord
  diagram.
-/

open scoped Manifold

namespace Vassiliev

open Knot Knot.MarkedSingularLink

variable {A : Type*} [AddCommGroup A] {k : ℕ}

/-- Two knots have the same class in the quotient by isotopy exactly when they are isotopic. -/
theorem quot_mk_isotopicB_eq_iff
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Quot.mk Link.IsotopicB L = Quot.mk Link.IsotopicB L' ↔ L.IsotopicB L' := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  exact (Equivalence.eqvGen_iff ⟨Link.IsotopicB.refl, Link.IsotopicB.symm,
    Link.IsotopicB.trans⟩).1 (Quot.eqvGen_exact h)

/-- The value of the extension at `K` is the alternating sum of the invariant over every
positive complete resolution of `K`. -/
theorem skeinExtension_eq_sum
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    skeinExtension v K = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (Quot.mk _ (T ε)) :=
  sum_eq_of_isPositiveResolution K (exists_isPositiveResolution K).choose_spec hT
    (fun L => v (Quot.mk _ L)) fun _ _ h => congrArg v (Quot.sound h)

/-- On a knot, regarded as a singular knot without double points, the extension takes the value
of the invariant. -/
theorem skeinExtension_ofLink
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    skeinExtension v (ofLink L) = v (Quot.mk _ L) := by
  obtain ⟨F, hF, -, hc⟩ := (exists_isPositiveResolution (ofLink L)).choose_spec
  have hT : ∀ ε, (exists_isPositiveResolution (ofLink L)).choose ε = L := by
    intro ε
    refine Link.ext fun i t => ?_
    rw [hc ε i t, show (fun j : Fin 0 => if ε j then (1 : ℝ) else -1) = 0 from
      Subsingleton.elim _ _, hF.2.1 i t]
    rfl
  unfold skeinExtension
  rw [Fintype.sum_unique, hT]
  simp

/-- The extension is a function of the singular knot: two marked singular knots with the same
curves, so two markings of one singular knot, take the same value. -/
theorem skeinExtension_eq_of_toFun_eq
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (h : ∀ i t, K' i t = K i t) :
    skeinExtension v K' = skeinExtension v K := by
  have swap : ∀ x y a b : EuclideanSpace ℝ (Fin 3),
      tripleProduct y x (b - a) = tripleProduct x y (a - b) := by
    intro x y a b
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  obtain ⟨σ, s, hbr⟩ := K.exists_perm_sameParam_branch K' h
  have hT := (exists_isPositiveResolution K).choose_spec
  set T := (exists_isPositiveResolution K).choose
  obtain ⟨F, hF, hpos, hc⟩ := hT
  have hT' : K'.IsPositiveResolution fun ε => T fun l => ε (σ.symm l) := by
    refine ⟨_, hF.of_sameParam_branch h hbr, fun w j hj => ?_, fun ε i t => ?_⟩
    · have hupd : ∀ x : ℝ, (fun l => Function.update w j x (σ.symm l)) =
          Function.update (fun l => w (σ.symm l)) (σ j) x := fun x => by
        funext l
        simp [Function.update_apply, Equiv.symm_apply_eq]
      have hpt : ∀ b, (fun x => F (fun l => Function.update w j x (σ.symm l)) (K'.branch j b).1
            (K'.branch j b).2) =
          fun x => F (Function.update (fun l => w (σ.symm l)) (σ j) x)
            (K.branch (σ j) (xor b (s j))).1 (K.branch (σ j) (xor b (s j))).2 := fun b => by
        funext x
        rw [hupd x]
        exact hF.apply_eq_of_sameParam _ (hbr j b)
      have hL := hpos (fun l => w (σ.symm l)) (σ j) (by simpa using hj)
      rw [hF.velocity_eq_of_sameParam _ (hbr j true), hF.velocity_eq_of_sameParam _ (hbr j false),
        hpt true, hpt false]
      cases hs : s j
      · simpa [hs] using hL
      · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
        rw [swap]
        exact hL
    · exact hc (fun l => ε (σ.symm l)) i t
  rw [skeinExtension_eq_sum v hT', skeinExtension_eq_sum v ⟨F, hF, hpos, hc⟩]
  exact Cube.sum_comp_perm σ.symm fun ε => v (Quot.mk _ (T ε))

/-- The knots of a positive complete resolution of a singular knot `K` with `k + 1` double
points that have a positive crossing (`b` true) or a negative crossing (`b` false) at the
`j`-th double point form a positive complete resolution of a singular knot with `k` double
points, the other double points of `K`. -/
theorem exists_isPositiveResolution_insertNth
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1)) (b : Bool) :
    ∃ K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      (∀ l, K'.branch l = K.branch (j.succAbove l)) ∧
        K'.IsPositiveResolution fun ε => T (j.insertNth b ε) := by
  obtain ⟨K', hbr, hK'⟩ := hT.exists_face (e := j.succAbove) Fin.succAbove_right_injective
    fun _ => b
  refine ⟨K', hbr, ?_⟩
  simpa only [Cube.extend_succAbove] using hK'

/-- **The Vassiliev skein relation**: `v(K) = v(K₊) - v(K₋)`, where the positive resolution of
`K₊` consists of the knots of a positive resolution of `K` with a positive crossing at the
`j`-th double point, and that of `K₋` of those with a negative crossing there. -/
theorem skeinExtension_eq_sub
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1))
    {Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (hp : Kp.IsPositiveResolution fun ε => T (j.insertNth true ε))
    (hn : Kn.IsPositiveResolution fun ε => T (j.insertNth false ε)) :
    skeinExtension v K = skeinExtension v Kp - skeinExtension v Kn := by
  rw [skeinExtension_eq_sum v hT, skeinExtension_eq_sum v hp, skeinExtension_eq_sum v hn]
  exact Cube.sum_insertNth (fun ε => v (Quot.mk _ (T ε))) j

/-- Every singular knot `K` with `k + 1` double points has two singular knots `K₊` and `K₋` with
`k` double points such that `v(K) = v(K₊) - v(K₋)` for every invariant `v`. -/
theorem exists_skeinExtension_eq_sub
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)) :
    ∃ Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      ∀ (B : Type*) [AddCommGroup B]
        (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → B),
        skeinExtension v K = skeinExtension v Kp - skeinExtension v Kn := by
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  obtain ⟨Kp, -, hp⟩ := exists_isPositiveResolution_insertNth hT 0 true
  obtain ⟨Kn, -, hn⟩ := exists_isPositiveResolution_insertNth hT 0 false
  exact ⟨Kp, Kn, fun B _ v => skeinExtension_eq_sub v hT 0 hp hn⟩

/-- A homomorphism of the groups of values carries the extension of an invariant to the
extension of its composition with the invariant. -/
theorem map_skeinExtension {B : Type*} [AddCommGroup B] (f : A →+ B)
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    f (skeinExtension v K) = skeinExtension (fun c => f (v c)) K := by
  simp only [skeinExtension, map_sum, map_zsmul]

/-- On the singular knot with one double point between the trivial knot and the left trefoil
the extension takes the value `v(O) - v(T)`. -/
theorem skeinExtension_trefoilCrossingSingular
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    skeinExtension v trefoilCrossingSingular =
      v (Quot.mk _ unknot) - v (Quot.mk _ leftTrefoil) := by
  rw [skeinExtension_eq_sum v isPositiveResolution_trefoilCrossingResolution]
  have e := Cube.sum_fin_one fun ε => v (Quot.mk Link.IsotopicB (trefoilCrossingResolution ε))
  have e' : ∑ ε : Fin 1 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      v (Quot.mk Link.IsotopicB (trefoilCrossingResolution ε)) =
        v (Quot.mk _ (trefoilCrossingResolution fun _ => true)) -
          v (Quot.mk _ (trefoilCrossingResolution fun _ => false)) := e
  rw [e', Quot.sound trefoilCrossingResolution_true_isotopic, trefoilCrossingResolution_false]

/-- On the singular knot with two double points whose positive resolution consists of the left
trefoil and three trivial knots the extension takes the value `v(T) - v(O)`. -/
theorem skeinExtension_trefoilUnfoldSingular
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    skeinExtension v trefoilUnfoldSingular =
      v (Quot.mk _ leftTrefoil) - v (Quot.mk _ unknot) := by
  rw [skeinExtension_eq_sum v isPositiveResolution_trefoilUnfoldResolution]
  have e := Cube.sum_fin_two fun ε => v (Quot.mk Link.IsotopicB (trefoilUnfoldResolution ε))
  have e' : ∑ ε : Fin 2 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      v (Quot.mk Link.IsotopicB (trefoilUnfoldResolution ε)) =
        v (Quot.mk _ (trefoilUnfoldResolution ![true, true])) -
          v (Quot.mk _ (trefoilUnfoldResolution ![true, false])) -
            v (Quot.mk _ (trefoilUnfoldResolution ![false, true])) +
              v (Quot.mk _ (trefoilUnfoldResolution ![false, false])) := e
  rw [e', Quot.sound trefoilUnfoldResolution_true_true_isotopic,
    Quot.sound trefoilUnfoldResolution_true_false_isotopic,
    Quot.sound trefoilUnfoldResolution_false_true_isotopic, trefoilUnfoldResolution_false_false]
  abel

/-- A knot invariant has order at most `d` exactly when its extension vanishes on every
singular knot with more than `d` double points. -/
theorem isVassilievOfOrderLE_iff_skeinExtension (d : ℕ)
    (v : Quot (Link.IsotopicB : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
      _ → Prop) → A) :
    Link.IsVassilievOfOrderLE d (fun L => v (Quot.mk _ L)) ↔
      ∀ (k : ℕ)
        (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
        d < k → skeinExtension v K = 0 := by
  constructor
  · rintro ⟨-, h⟩ k K hk
    obtain ⟨F, hF, -, hc⟩ := (exists_isPositiveResolution K).choose_spec
    exact h k K _ hk ⟨F, hF, hc⟩
  · intro h
    exact Link.isVassilievOfOrderLE_of_exists_isPositiveResolution d _
      (fun L L' hL => congrArg v (Quot.sound hL))
      fun k K hk => ⟨_, (exists_isPositiveResolution K).choose_spec, h k K hk⟩

/-- The extension of an invariant of order at most `d` takes the same value on two singular
knots with `d` double points that have the same chord diagram. -/
theorem skeinExtension_eq_of_chordDiagram_eq {d : ℕ}
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (hv : ∀ (k : ℕ)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      d < k → skeinExtension v K = 0)
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d}
    (h : K.chordDiagram = K'.chordDiagram) : skeinExtension v K = skeinExtension v K' := by
  have hord := (isVassilievOfOrderLE_iff_skeinExtension d v).2 hv
  have hsym := isSymbol_braidSymbol hord
  have hK : K.chordDiagram.order = d := MarkedSingularLink.order_chordDiagram K
  have hK' : K'.chordDiagram.order = d := MarkedSingularLink.order_chordDiagram K'
  rw [skeinExtension, skeinExtension]
  rw [(hsym ⟨K.chordDiagram, hK⟩).2 d K _ rfl (exists_isPositiveResolution K).choose_spec,
    (hsym ⟨K'.chordDiagram, hK'⟩).2 d K' _ rfl (exists_isPositiveResolution K').choose_spec]
  congr 1
  exact Subtype.ext h

end Vassiliev
