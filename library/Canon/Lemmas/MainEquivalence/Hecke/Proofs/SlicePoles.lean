import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepModification
import Canon.Lemmas.MainEquivalence.Parabolic.PoleTargets

/-!
# Poles of chains over a part

Let a chain over a part map to the transport of a chain over the whole. The first bundle of the
latter is then a modification of that of the former. The orders of its poles do not change along
maps of chains over the part.

## Main definitions and results

* `MainEquivalence.stepLabel`: the labels of the points of a chain over a part.
* `MainEquivalence.hasPolesLE_stepModification`: the poles do not change with the chain.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
  LanglandsTheory.Hecke DerivedGeometry

namespace MainEquivalence

section General

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {D Y Y' Z Z' W : Over B} {T : SchemeTorsor G D}
  {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {R : SchemeTorsor G Z} {R' : SchemeTorsor G Z'}
  {b : D ⟶ Y} {b' : D ⟶ Y'} {f : Z ⟶ Y} {f' : Z' ⟶ Y'} {g : Y' ⟶ Y} {c : D ⟶ W} {i : Z ⟶ W}
  {i' : Z' ⟶ W}

/-- Lifts of maps to a torsor are equal if the maps and their bases are. -/
theorem comp_liftHom_eq [Mono c] (t : MapOver b T P) (t' : MapOver b' T P') (θ : MapOver g P' P)
    (h : t'.hom ≫ θ.hom = t.hom) (e : MapOver f R P) (e' : MapOver f' R' P') {a : Z ⟶ D}
    {a' : Z' ⟶ D} (ha : a ≫ b = f) (ha' : a' ≫ b' = f') (hi : a ≫ c = i) (hi' : a' ≫ c = i')
    {S : Over B} {u : S ⟶ R.tot} {v : S ⟶ R'.tot} (h₁ : u ≫ e.hom = v ≫ e'.hom ≫ θ.hom)
    (h₂ : u ≫ R.proj ≫ i = v ≫ R'.proj ≫ i') :
    u ≫ (t.lift e a ha).hom = v ≫ (t'.lift e' a' ha').hom := by
  refine t.isPullback.hom_ext ?_ ((cancel_mono c).1 ?_)
  · rw [Category.assoc, MapOver.lift_hom_fst, h₁, ← h, Category.assoc, ← Category.assoc _ t'.hom,
      MapOver.lift_hom_fst]
  · simp only [Category.assoc, (t.lift e a ha).isPullback.w_assoc,
      (t'.lift e' a' ha').isPullback.w_assoc, hi, hi', h₂]

end General

section Bundles

variable {k L I : Type u} [Field k] [IsAlgClosed k] [CommRing L] [HopfAlgebra k L] [Fintype I]
  {X D : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {E E' C : BunPoint X (hopfGroup k L)} {x : I → (testScheme E.algebra ⟶ X)}
  {x' : I → (testScheme E'.algebra ⟶ X)} {φ : E.algebra ⟶ C.algebra} {φ' : E'.algebra ⟶ C.algebra}
  {T : SchemeTorsor (hopfGroup k L) D}
  {bs : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C.algebra)}
  {bt : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}
  {bt' : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E'.algebra)}
  {s : MapOver bs T C.torsor} {t : MapOver bt T E.torsor} {t' : MapOver bt' T E'.torsor}
  {a : graphsComplement (paramTuple x φ.hom) ⟶ D} {a' : graphsComplement (paramTuple x' φ'.hom) ⟶ D}
  {hs : a ≫ bs = graphsComplementι (paramTuple x φ.hom)} {ht : a ≫ bt = offToBase x φ.hom}
  {hs' : a' ≫ bs = graphsComplementι (paramTuple x' φ'.hom)} {ht' : a' ≫ bt' = offToBase x' φ'.hom}

/-- **Modifications of two bundles with a map**, given by one common restriction, have the same
poles. -/
theorem hasPolesLE_ofBundleMaps [Mono bs] (m : E ⟶ E')
    (hx : paramTuple x (BunPoint.Hom.map m).hom = x') (hm : BunPoint.Hom.map m ≫ φ' = φ)
    (h₀ : t'.hom ≫ (BunPoint.Hom.torsor m).hom = t.hom) {n : ℕ} {c : Fin n → Fin n → L}
    (hc : FDComod.IsComatrix (k := k) c) {p : I → ℤ}
    (h : HasPolesLE p c (ofBundleMaps x' φ' s t' a' hs' ht').off) :
    HasPolesLE p c (ofBundleMaps x φ s t a hs ht).off := by
  refine HasPolesLE.of_target (g := (BunPoint.Hom.map m).hom) hx
    (M := ofBundleMaps x φ s t a hs ht) (M' := ofBundleMaps x' φ' s t' a' hs' ht')
    (BunPoint.Hom.torsor m) (congrArg CommAlgCat.Hom.hom hm) (MapOver.idMap C.torsor rfl)
    (fun {S u v} h₁ h₂ ↦ ?_) hc h
  have key := comp_liftHom_eq t t' (BunPoint.Hom.torsor m) h₀
    (MapOver.ofPullback E.torsor (offToBase x φ.hom))
    (MapOver.ofPullback E'.torsor (offToBase x' φ'.hom)) ht ht' hs hs' h₁ h₂
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.hom) key).trans
    (Category.assoc _ _ _))).trans (congrArg (u ≫ ·) (Category.comp_id _).symm)

end Bundles

/-- The label of a punctured point of a chain over an operation. -/
def stepLabel {σ : ModuleOperation.{u + 1}} {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (N : GlobalNode σ) (v : (curveFibre X G σ).obj) (s : StepLabel N v) :
    Fin σ.tgt.size :=
  ModuleOperation.labelMap (eqToHom (operation_eq v).symm) s.down.1

variable {ρ σ : ModuleOperation.{u + 1}} {k L : Type u} [Field k] [IsAlgClosed k] [CommRing L]
  [HopfAlgebra k L] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {o : ρ ⟶ σ} {N : GlobalNode σ}

/-- **The poles of a chain over a part do not change with the parameters of the part.** -/
theorem hasPolesLE_stepModification (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)
    {v v' : (curveFibre X (hopfGroup k L) σ).obj} (n : v ⟶ v')
    (y : (sliceTotal (curveTransport X (hopfGroup k L) o) v').obj) {m : ℕ}
    {c : Fin m → Fin m → L} (hc : FDComod.IsComatrix (k := k) c) {p : Fin σ.tgt.size → ℤ}
    (h : HasPolesLE (fun s ↦ p (stepLabel N v' s)) c (stepModification hN hN' y).off) :
    HasPolesLE (fun s ↦ p (stepLabel N v s)) c (stepModification hN hN'
      (show (sliceTotal (curveTransport X (hopfGroup k L) o) v).obj from ⟨y.1, n ≫ y.2⟩)).off := by
  obtain ⟨V, rfl⟩ := v
  obtain ⟨⟨A, B, P, T, r, hr, hr'⟩, hV⟩ := v'
  obtain rfl : A = V.operation := hV
  have := isIso_stepSource_map y
  have : IsIso (testHom (stepSource y).map) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (stepSource y).map.op))
  have : Mono (sourceBase (stepSource y) (cutAt (stepChain y) (GlobalCut.start ρ))
      (nodeAt ((curveTransport X (hopfGroup k L) o).obj (stepChain y)) N)) :=
    mono_comp (domainι _ _) (X ◁ testHom (stepSource y).map)
  let _ : Fintype (StepLabel N ⟨V, rfl⟩) := Fintype.ofFinite _
  have hn := (congrArg Subtype.val (cutAt_lift n (GlobalCut.start _))).le
  refine hasPolesLE_ofBundleMaps (GlobalChain.cutMap n.1 hn) (funext fun s ↦ ?_)
    (Category.assoc _ _ _).symm (sourceMap_cutMap n.1 (stepTarget y).1 _ _ hn _
      (stepStart_le hN y) (stepStart_le (o := o) hN ⟨y.1, n ≫ y.2⟩)) hc h
  refine Eq.trans ?_ (n.1.points_eq s.down.1).symm
  rw [show GlobalChain.Hom.operation n.1 = 𝟙 V.operation from hom_operation n]
  exact congrArg (· ≫ _) (algHomEquivSpec_eq_testHom _)

end MainEquivalence
