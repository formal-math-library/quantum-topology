/-
Steps between sides carry readings of elements up to sign to readings of the same elements.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SmallVertices
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.ElementReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SignedSteps

/-!
# Readings of one element up to sign

An element of the Floer homology over the integers of a based manifold, up to sign, is read in the
pairs of handlebodies of all its sides with handles.  Isotopies and bends carry its readings to each
other.  When no side is a ball this is so because composites of steps are unique, and for the
three-sphere because the groups are infinite cyclic.

## Main definitions

* `RefinedNotions.SignedNaturality.PlainReading.IsNatural`: steps carry readings of an element along.

## Main results

* `RefinedNotions.SignedNaturality.GroupReading.isNatural`: manifolds without sides that are balls.
* `RefinedNotions.SignedNaturality.PlainReading.isNatural_of_subsingleton`: manifolds with a diagram
  that has one generator.
-/

noncomputable section

open CategoryTheory FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions StatementNotions.SignedFloerLimit
open scoped Manifold ContDiff Polynomial

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {M : ModelTheory signedPairs SignedGroup.{0}}

/-- Composites of isotopies and bends carry the readings of an element up to sign to readings of the
same element. -/
def PlainReading.IsNatural (G : PlainReading s M) : Prop :=
  ∀ {i j : Σ n : FloerVertex X .hat s, VertexReading n}
    {c : M.toBendTheory.obj (.ofBodyPair i.2.pair) ≅ M.toBendTheory.obj (.ofBodyPair j.2.pair)},
    IsPairStep M c → ∀ {o : i.1.diagram.Orientations} {o' : j.1.diagram.Orientations}
      (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o') {x : integralGroup i.1 o}
      {y : integralGroup j.1 o'}, SignedFloerLimit.of i.1 o x = SignedFloerLimit.of j.1 o' y →
        G.point ho (P := .ofBodyPair i.2.pair) ⟨i.2.isDiagramPair, rfl⟩ x ≫ c.hom =
          G.point ho' (P := .ofBodyPair j.2.pair) ⟨j.2.isDiagramPair, rfl⟩ y

/-- The readings of zero. -/
theorem SignedGroup.point_zero_comp {A A' : Type} [AddCommGroup A] [AddCommGroup A']
    {B : SignedGroup.{0}} (φ : ofGroup A ⟶ B) (ψ : ofGroup A' ⟶ B) :
    point (0 : A) ≫ φ = point (0 : A') ≫ ψ := by
  obtain ⟨f, hf, rfl⟩ := exists_homMk φ
  obtain ⟨g, hg, rfl⟩ := exists_homMk ψ
  have h : ∀ {A : Type} [AddCommGroup A] (k : ℤ), zmultiplesHom A 0 k = 0 := by simp
  exact homMk_eq_iff.2 ⟨1, Submonoid.one_mem _, fun k => (congrArg g (h k)).trans
    ((map_zero g).trans ((map_zero f).symm.trans (congrArg f (h k)).symm))⟩

/-- The group of a vertex in the object of its side. -/
theorem GroupReading.homAll_comp_sideIso (G : GroupReading s M) (H : HasSurfaceSystem .hat s)
    (hne : ∀ n : FloerVertex X .hat s, (n.diagram.spinGenerators s).Nonempty)
    (r : ∀ V : BasedSide X, VertexReading (vertexOver .hat s V))
    (i : Σ n : FloerVertex X .hat s, VertexReading n) {o : i.1.diagram.Orientations}
    (ho : IsAbsoluteFor s o) : G.homAll ho (P := .ofBodyPair i.2.pair) ⟨i.2.isDiagramPair, rfl⟩ ≫
      (sideIso M H hne r i).hom = G.sideHom H hne r ho := by
  obtain ⟨hP, hg⟩ := (exists_sideDiffeo hne r i).choose_spec
  have h1 : IsUnsignedPair s i.1.diagram i.2.chart (.ofBodyPair i.2.pair) :=
    ⟨i.2.isDiagramPair, rfl⟩
  have h2 : IsDiagramPair s i.1.diagram _ (r i.1.side).pair := (hP ▸ h1.map _).toIsDiagramPair
  rw [G.sideHom_eq H hne r ho h2 (funext fun x => ?_)]
  · exact G.homAll_map ho _ h1 hP ⟨h2, rfl⟩
  · have h3 := hg ((exists_sideDiffeo hne r i).choose.symm x)
    rw [show (exists_sideDiffeo hne r i).choose ((exists_sideDiffeo hne r i).choose.symm x) = x from
      (exists_sideDiffeo hne r i).choose.toDiffeomorph.apply_symm_apply x] at h3
    exact h3.symm

/-- **Steps carry readings of an element along**, when no side of the manifold is a ball. -/
theorem GroupReading.isNatural (G : GroupReading s M) (hM : M.toBendTheory.TowersAgree)
    (hne : ∀ n : FloerVertex X .hat s, (n.diagram.spinGenerators s).Nonempty)
    (hpos : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus)
    (hstep : ∀ {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'},
      Nontrivial (integralGroup n o) → IsSignedStepMap n n' o o' e →
        (IsAbsoluteFor s o ↔ IsAbsoluteFor s o'))
    (hcan : ∀ {n : FloerVertex X .hat s} {o : n.diagram.Orientations}, IsAbsoluteFor s o →
      Nontrivial (integralGroup n o) → IsInCanonicalClass n o) : G.IsNatural := by
  intro i j c hc o o' ho ho' x y hxy
  let H : HasSurfaceSystem .hat s := ⟨hpos, fun {n _ _ _} => IsSurfaceMap.areHomotopic (hpos n)⟩
  let r (V : BasedSide X) : VertexReading (vertexOver .hat s V) :=
    (nonempty_vertexReading (hpos _) (hne _)).some
  obtain ⟨F, hF, rfl⟩ | ⟨h1, h2⟩ := exists_or_of_eq (G.isGroupoid_isAbsoluteComposite H hne r)
    (fun h hN => ⟨hstep hN h, G.isSideComposite_of_isSignedStepMap H hne r hstep hN h⟩) hxy
  swap
  · obtain rfl : x = 0 := by_contra fun hx => hx (h1 (hcan ho ⟨x, 0, hx⟩))
    obtain rfl : y = 0 := by_contra fun hy => hy (h2 (hcan ho' ⟨y, 0, hy⟩))
    exact (Category.assoc _ _ _).trans (SignedGroup.point_zero_comp _ _)
  rcases subsingleton_or_nontrivial (integralGroup i.1 o) with _ | hN
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [map_zero]
    exact (Category.assoc _ _ _).trans (SignedGroup.point_zero_comp _ _)
  obtain ⟨φ, hφ, e⟩ := (hF hN).2 ho ho'
  refine (PlainReading.point_apply ?_ x).symm
  refine (cancel_mono (sideIso M H hne r j).hom).1 ?_
  rw [Category.assoc, G.homAll_comp_sideIso, e, Category.assoc, ← Iso.trans_hom c,
    ← hc.sideIso_trans H hne r hM hφ, Iso.trans_hom, ← Category.assoc, G.homAll_comp_sideIso]

/-- On the homology of the hat flavour the variable acts as zero. -/
theorem smul_eq_coeff_smul {G : Type*} {c : G → G → ℤ → ℤ} (p : ℤ[X])
    (x : levelHomology c Flavour.hat.levels) : p • x = p.coeff 0 • x := by
  have hX : ∀ y : levelHomology c Flavour.hat.levels, (Polynomial.X : ℤ[X]) • y = 0 := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
    obtain ⟨v, hv⟩ := (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)).surjective y.1
    rw [Submodule.coe_smul, ← hv, Module.AEval'.X_smul_of,
      ContactCurves.CobordismReduction.lowerLevel_hat_eq_zero]
    exact map_zero _
  conv_lhs => rw [← Polynomial.divX_mul_X_add p]
  rw [add_smul, mul_smul, hX, smul_zero, zero_add, eq_intCast, Int.cast_smul_eq_zsmul]

/-- **Isomorphisms from a group with few automorphisms** are equal up to sign. -/
theorem SignedGroup.map_eq_of_isIso {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ f : A ≃+ A, (∀ x, f x = x) ∨ ∀ x, f x = -x) (e : A ≃+ B) (φ : ofGroup A ⟶ ofGroup B)
    [hφ : IsIso φ] : map e.toAddMonoidHom = φ := by
  obtain ⟨f, hf, rfl⟩ := exists_homMk φ
  let f' : A ≃+ B := .ofBijective (f : A →+ B) (bijective_of_isIso hφ)
  have h1 : ∀ x, f' x = e (f'.trans e.symm x) := fun x => (e.apply_symm_apply _).symm
  exact map_eq_iff.2 ((hA (f'.trans e.symm)).imp (fun h x => (h1 x).trans (congrArg e (h x)))
    fun h x => (h1 x).trans ((congrArg e (h x)).trans (map_neg e x)))

/-- **Steps carry readings of an element along**, when some diagram has at most one generator and
all generators of a diagram belong to one structure. -/
theorem PlainReading.isNatural_of_subsingleton (G : PlainReading s M) {n₀ : FloerVertex X .hat s}
    (h₀ : Subsingleton (n₀.diagram.spinGenerators s))
    (hG : ∀ {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
      {F : BasedSurface} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
      (h : IsUnsignedPair s n.diagram d P), IsIso (G.homAll ho h))
    (hcan : ∀ {n : FloerVertex X .hat s} {o : n.diagram.Orientations}, IsAbsoluteFor s o →
      Nontrivial (integralGroup n o) → IsInCanonicalClass n o) : G.IsNatural := by
  intro i j c hc o o' ho ho' x y hxy
  obtain ⟨F, -, rfl⟩ | ⟨h1, h2⟩ := exists_or_of_eq (q := fun _ _ _ => True)
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ (fun _ => trivial) hxy
  swap
  · obtain rfl : x = 0 := by_contra fun hx => hx (h1 (hcan ho ⟨x, 0, hx⟩))
    obtain rfl : y = 0 := by_contra fun hy => hy (h2 (hcan ho' ⟨y, 0, hy⟩))
    exact (Category.assoc _ _ _).trans (SignedGroup.point_zero_comp _ _)
  refine (PlainReading.point_apply ?_ x).symm
  have := hG ho' (P := .ofBodyPair j.2.pair) ⟨j.2.isDiagramPair, rfl⟩
  have := hG ho (P := .ofBodyPair i.2.pair) ⟨i.2.isDiagramPair, rfl⟩
  refine (IsIso.eq_comp_inv _).1 (SignedGroup.map_eq_of_isIso (fun f => ?_) F.toAddEquiv _)
  have hf : ∀ (p : ℤ[X]) (x : integralGroup i.1 o), f (p • x) = p • f x := fun p x =>
    (congrArg f (smul_eq_coeff_smul p x)).trans ((map_zsmul f _ x).trans
      (smul_eq_coeff_smul p (f x)).symm)
  let f' : integralGroup i.1 o ≃ₗ[ℤ[X]] integralGroup i.1 o := { f with map_smul' := hf }
  exact (eq_refl_or_eq_neg h₀ f').imp (fun h => LinearEquiv.congr_fun h) LinearEquiv.congr_fun

end RefinedNotions.SignedNaturality

end
