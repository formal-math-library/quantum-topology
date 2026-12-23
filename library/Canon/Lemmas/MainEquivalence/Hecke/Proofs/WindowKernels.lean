import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointSheaves
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedValues

/-!
# Values of Hecke colours and kernels of the Satake category

The value of the kernel of an object of the Satake category at a pair of loops `l₀`, `l₁` is that of
a crystal on the lattice ambient at the loop `l₀⁻¹ l₁`.  So it is the value of a Hecke colour at a
point of the affine Grassmannian with the class of this loop, if that comes from the same crystal.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_satakeKernel_pointsTo_iso`: the kernel at a pair of loops.
* `SatakeTheory.MainEquivalence.nonempty_windowValue_iso_satakeKernel`: both values.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
  LanglandsTheory.Hecke LanglandsSpectral SSet
open SatakeTheory.Tori SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap)
open LanglandsStatement.FactorisationOperation (identity)

namespace SatakeTheory.MainEquivalence

/-- A pair of loops is, up to a translation, the pair of `1` and their quotient. -/
theorem nonempty_pointsTo_lastPair_natTrans {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {A : CommAlgCat.{u} k} (l : Fin 2 → LoopGroup k H A) :
    Nonempty ((pointsTo (Z := framedChains k H 2) ⟨A, l⟩).comp (OneLabel.lastPair k H) ⟶
      (LoopFamily.ofLoop ((l 0)⁻¹ * l 1)).point.comp (framedToLoops k H 1)) := by
  let a : (framedChains k H 2).obj := (⟨A, l⟩ : FramedChain k H 2)
  let F := (LoopFamily.ofLoop ((l 0)⁻¹ * l 1)).point.comp (framedToLoops k H 1)
  have e (g : LoopGroup k H A) : (DiscChange.ofUnit (𝟙 A) 1).loops H g = g := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
  have h₀ : (1 : LoopGroup k H A)⁻¹ * (l 0)⁻¹ * (DiscChange.ofUnit (𝟙 A) 1).loops H (l 0) ∈
      (ArcGroup.toLoopGroup k H A).range := by
    rw [e, inv_one, one_mul, inv_mul_cancel]
    exact one_mem _
  have h₁ : ((DiscChange.ofUnit (𝟙 A) 1).loops H ((l 0)⁻¹ * l 1))⁻¹ * (l 0)⁻¹ *
      (DiscChange.ofUnit (𝟙 A) 1).loops H (l 1) ∈ (ArcGroup.toLoopGroup k H A).range := by
    rw [e, e, mul_assoc, inv_mul_cancel]
    exact one_mem _
  let m : (OneLabel.lastPair k H).obj a ⟶ F.obj ⟨A, 𝟙 A⟩ :=
    (⟨DiscChange.ofUnit (𝟙 A) 1, (l 0)⁻¹, Fin.forall_fin_two.2 ⟨h₀, h₁⟩⟩ :
      LoopChain.Hom ((OneLabel.lastPair k H).obj a) (F.obj ⟨A, 𝟙 A⟩))
  exact nonempty_pointsTo_comp_natTrans (a := a) (OneLabel.lastPair k H) F
    (IsHomLift.map (loopPrestack k H (Fin 2)).p m)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}

section Loops

variable (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP) (V' : ρ.SatakeCategory P)
  (hV' : LevelFunctors.start V' ≤ N) {A : CommAlgCat.{u} k}

/-- The crystal of an object of the Satake category at the pair of `1` and a loop. -/
theorem nonempty_satakeCrystal_loop_iso {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ N g) :
    Nonempty ((crystalPullback ((LoopFamily.ofLoop g).point.comp (framedToLoops k H 1))).obj
        ((satakeCrystal L).obj V') ≅
      (crystalPullback (toSpec A)).obj ((schemeInverse (loopPointOver hg)).obj
        ((L.crystal N).obj ⟨_, LevelFunctors.mem hV'⟩))) := by
  let F := (LoopFamily.ofLoop g).point.comp (framedToLoops k H 1)
  have e (z : (ofFunctor (coyoneda.obj (op A))).obj) :
      (DiscChange.ofUnit z.2 1).loops H g = LoopChain.between (F.obj z) 0 1 :=
    ((congrArg (· * (DiscChange.ofUnit z.2 1).loops H g) inv_one).trans (one_mul _)).symm
  have hF (z) : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1
      (F.obj z) := (congrArg (OneLabel.HasLevel ρ N) (e z)).mp (hg.push z.2)
  refine L.nonempty_pullback_iso_window (F := F) hF hV' (w := (toSpec A).comp
    (ofFunctorMap ((Scheme.schemePoints (.of k)).map (loopPointOver hg))))
      (comp_windowAtlas_eq hF (fun z => ?_) fun f => ?_)
  · exact mk_eq_mk_loopPointOver ((congrArg (· ≫ loopPointOver hg) (Category.comp_id _)).trans
      (map_loopPointOver hg z.2)) (hF z) (e z)
  · exact jet_arc_eq_one_of_loop_eq_one rfl rfl rfl rfl _

/-- **The kernel of an object of the Satake category at a pair of loops.** -/
theorem nonempty_satakeKernel_pointsTo_iso {l : Fin 2 → LoopGroup k H A}
    (hg : OneLabel.HasLevel ρ N ((l 0)⁻¹ * l 1)) :
    Nonempty ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2) ⟨A, l⟩))).obj
        (satakeKernel L V') ≅
      (toSheafColours _).obj ((crystalPullback (toSpec A)).obj
        ((schemeInverse (loopPointOver hg)).obj
          ((L.crystal N).obj ⟨_, LevelFunctors.mem hV'⟩)))) := by
  obtain ⟨j⟩ := nonempty_satakeCrystal_loop_iso L V' hV' hg
  obtain ⟨t⟩ := nonempty_pointsTo_lastPair_natTrans l
  obtain ⟨t⟩ := nonempty_colourPullback_iso t
  let t := t.app ((toSheafColours _).obj ((satakeCrystal L).obj V'))
  rw [colourPullback_deRhamMap_comp_obj] at t
  exact ⟨t ≪≫ ((toSheafColoursIso (deRhamMap ((LoopFamily.ofLoop ((l 0)⁻¹ * l 1)).point.comp
    (framedToLoops k H 1)))).app ((satakeCrystal L).obj V')).symm ≪≫ (toSheafColours _).mapIso j⟩

end Loops

variable [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP) (V' : ρ.SatakeCategory P)

/-- **Window values are those of the kernel of the Satake category** at pairs of loops. -/
theorem nonempty_windowValue_iso_satakeKernel (hV' : LevelFunctors.start V' ≤ N)
    {a : (openGrassmannian H V).obj}
    (h : HasWindowValue hV ht hL J ((L.crystal N).obj ⟨_, LevelFunctors.mem hV'⟩) a)
    {l : Fin 2 → LoopGroup k H ((openGrassmannian H V).p.obj a)}
    (hl : (movingClass hV ht).cls a = loopTorsorClass k H _ ((l 0)⁻¹ * l 1)) :
    Nonempty ((colourPullback (deRhamMap (pointsTo (openPointChain hL a)))).obj
        ((toSheafColours _).obj J) ≅
      (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2) ⟨_, l⟩))).obj
        (satakeKernel L V')) := by
  obtain ⟨hc, ⟨i⟩⟩ := h
  have hg : OneLabel.HasLevel ρ N ((l 0)⁻¹ * l 1) := isLoopClass_loopTorsorClass.1 (hl ▸ hc)
  rw [classWindow_eq_loopPointOver hc hg hl.symm] at i
  obtain ⟨j⟩ := nonempty_colourPullback_pointsTo_iso (openPointChain hL a) J
  obtain ⟨j'⟩ := nonempty_satakeKernel_pointsTo_iso L V' hV' hg
  exact ⟨j ≪≫ (toSheafColours _).mapIso ((crystalPullback (toSpec _)).mapIso i) ≪≫ j'.symm⟩

end SatakeTheory.MainEquivalence

end
