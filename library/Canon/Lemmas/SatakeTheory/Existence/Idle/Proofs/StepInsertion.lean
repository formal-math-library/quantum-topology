import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.SatakeTheory.Existence.Idle.OneRun
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadFull
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadImages
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootPairs

/-!
# Chains with a step inserted and two roots

Let chains over an operation be read over two steps, such that the union of the steps and one of
the steps are read from images of the chain.  Then a chain with two roots gives a chain with roots
of the two steps: the first root is that of the union and the second one that of the step.  This is
fully faithful.

## Main definitions and results

* `SatakeTheory.StepInsertion`, `SatakeTheory.nonempty_stepInsertion`: the chains read;
* `SatakeTheory.StepInsertion.bijective_map`: their maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke SSet
open DerivedGeometry.ClassicalPrestack (FiberProductPoint fiberProductFst fiberProductSnd)

namespace SatakeTheory

/-- A square over the image of a map gives one over its conjugate. -/
theorem comp_map_conj {C D : Type*} [Category* C] [Category* D] (R : C ⥤ D) {x x' y y' : C}
    {u v : D} {a : u ⟶ v} {b : u ⟶ R.obj x} {b' : v ⟶ R.obj x'} {n : x ⟶ x'}
    (h : a ≫ b' = b ≫ R.map n) (i : x ≅ y) (i' : x' ≅ y') :
    a ≫ b' ≫ R.map i'.hom = (b ≫ R.map i.hom) ≫ R.map (i.inv ≫ n ≫ i'.hom) := by
  rw [reassoc_of% h]
  simp

/-- Maps that agree after an isomorphism are equal. -/
theorem eq_of_comp_isIso {C : Type*} [Category* C] {u v w : C} {a a' : u ⟶ v} {b : v ⟶ w}
    (hb : IsIso b) (h : a ≫ b = a' ≫ b) : a = a' :=
  (cancel_mono b).1 h

/-- Where a functor is bijective on maps, maps between objects isomorphic to images are images. -/
theorem existsUnique_comp_map {C D : Type*} [Category* C] [Category* D] {R : C ⥤ D} {x x' : C}
    (hR : Function.Bijective (R.map : (x ⟶ x') → _)) {u v : D} {b : u ⟶ R.obj x} (hb : IsIso b)
    (b' : v ⟶ R.obj x') (a : u ⟶ v) : ∃! n : x ⟶ x', a ≫ b' = b ≫ R.map n := by
  obtain ⟨n, hn⟩ := hR.2 (inv b ≫ a ≫ b')
  exact ⟨n, ((IsIso.eq_inv_comp b).1 hn).symm, fun n' h =>
    hR.1 (((IsIso.eq_inv_comp b).2 h.symm).trans hn.symm)⟩

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ σ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  (r : NodeReading ρ h) {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ} {f' : otherOperation ρ h ⟶ σ'}
  {o' : ρ ⟶ σ'} (hf : r.Follows (.self σ) f o) (hf' : r.Follows (.self σ') f' o')

/-- The chain of a chain with two roots, read over another operation. -/
@[reducible] def readPairs : (rootPairs hL ρ).toBasedCategory ⥤ᵇ
    (operationFibre (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
      (otherOperation ρ h)).toBasedCategory :=
  ((fiberProductFst (localForget hL ρ) (localForget hL ρ)).comp (localForget hL ρ)).comp
    (readFibre chainBase_exists_lift chainBase_existsUnique_factor r)

variable {r}

variable {hL} in
/-- The chain of a chain with roots read over another operation. -/
@[reducible] def toReadPairs {Φ : (rootPairs hL ρ).toBasedCategory ⥤ᵇ
      (localFibre hL (otherOperation ρ h)).toBasedCategory}
    (e : Φ.comp (localForget hL (otherOperation ρ h)) = readPairs hL r)
    (z : (rootPairs hL ρ).obj) : forgetObj (Φ.obj z) ⟶ (readPairs hL r).obj z :=
  eqToHom (CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor e) z)

/-- **Chains with two roots read over two steps**, with the first root at the union of the steps and
the second one at one of the steps. -/
structure StepInsertion where
  /-- The chain read, with its roots. -/
  functor : (rootPairs hL ρ).toBasedCategory ⥤ᵇ
    (localFibre hL (otherOperation ρ h)).toBasedCategory
  forget_eq : functor.comp (localForget hL (otherOperation ρ h)) = readPairs hL r
  /-- The map to the image that joins the steps. -/
  union : functor.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
    ((fiberProductFst _ _).comp (localTransport hL o)).toFunctor ⋙ Functor.Fiber.fiberInclusion
  /-- The map to the image that keeps one of the steps. -/
  kept : functor.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
    ((fiberProductSnd _ _).comp (localTransport hL o')).toFunctor ⋙ Functor.Fiber.fiberInclusion
  union_chain (z : (rootPairs hL ρ).obj) : (RootedChainPoint.toChain k H X).map (union.app z) =
    (toReadPairs forget_eq z).1 ≫ readImage hf z.fst
  kept_chain (z : (rootPairs hL ρ).obj) : (RootedChainPoint.toChain k H X).map (kept.app z) =
    (toReadPairs forget_eq z).1 ≫ readMap z.iso.hom.1 (follows_fibre r z.iso.hom) ≫
      readImage hf' z.snd

namespace StepInsertion

variable {hL hf hf'} (J : StepInsertion hL hf hf') {z z' : (rootPairs hL ρ).obj}

theorem toReadPairs_naturality (m : z ⟶ z') : forgetMap (J.functor.map m) ≫
    toReadPairs J.forget_eq z' = toReadPairs J.forget_eq z ≫ (readPairs hL r).map m := by
  have key : ∀ {F G : (rootPairs hL ρ).obj ⥤ ChainFibre k H X (otherOperation ρ h)} (e : F = G),
      F.map m ≫ eqToHom (CategoryTheory.Functor.congr_obj e z') =
        eqToHom (CategoryTheory.Functor.congr_obj e z) ≫ G.map m := by
    rintro F _ rfl
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact key (congrArg BasedFunctor.toFunctor J.forget_eq)

theorem isIso_toReadPairs (z : (rootPairs hL ρ).obj) : IsIso (toReadPairs J.forget_eq z) :=
  have key : ∀ {A B : ChainFibre k H X (otherOperation ρ h)} (e : A = B), IsIso (eqToHom e) :=
    fun _ => inferInstance
  key _

theorem isMapOver_toReadPairs (z : (rootPairs hL ρ).obj) :
    IsMapOver (chainBase k H X) (𝟙 (otherOperation ρ h)) (toReadPairs J.forget_eq z).1 := by
  have key : ∀ {A B : ChainFibre k H X (otherOperation ρ h)} (e : A = B),
      IsMapOver (chainBase k H X) (𝟙 (otherOperation ρ h)) (eqToHom e).1 := by
    rintro A _ rfl
    exact ⟨A.2, A.2, rfl, Prod.ext (eqToHom_eq_comp rfl A.2 A.2.symm) rfl⟩
  exact key _

theorem isMapOver_union (z : (rootPairs hL ρ).obj) :
    IsMapOver (chainBase k H X) f ((RootedChainPoint.toChain k H X).map (J.union.app z)) := by
  rw [J.union_chain]
  exact ((J.isMapOver_toReadPairs z).comp (isMapOver_readImage hf z.fst)).congr
    (Category.id_comp f)

theorem isMapOver_kept (z : (rootPairs hL ρ).obj) :
    IsMapOver (chainBase k H X) f' ((RootedChainPoint.toChain k H X).map (J.kept.app z)) := by
  have h' := isMapOver_app (BasedCategory.whiskerRight (pairTransformation _ _)
    (readFibre chainBase_exists_lift chainBase_existsUnique_factor r)) z
  rw [J.kept_chain]
  exact ((J.isMapOver_toReadPairs z).comp ((h'.comp (isMapOver_readImage hf' z.snd)).congr
    (Category.id_comp f'))).congr (Category.id_comp f')

end StepInsertion

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ σ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ} {f' : otherOperation ρ h ⟶ σ'}
  {o' : ρ ⟶ σ'} (hf : r.Follows (.self σ) f o) (hf' : r.Follows (.self σ') f' o')
  (hs : IsStepSpan f f')

include hH hs in
/-- **Chains with two roots are read over two steps** for a connected reductive group. -/
theorem nonempty_stepInsertion : Nonempty (StepInsertion hL hf hf') := by
  obtain ⟨Φ, e, φ, ψ, hΦ, hφ, hψ⟩ := exists_readRooted hH
    (hR := exists_isHomLift_of_leftFibrations hL) (hR' := existsUnique_factor_of_leftFibrations hL)
    (hC := chainBase_exists_lift (H := H) (X := X)) (hC' := chainBase_existsUnique_factor) hf hf' hs
    (pairTransformation (localForget hL ρ) (localForget hL ρ))
  have he (z : (rootPairs hL ρ).obj) : (eqToHom e).app z = (toReadPairs hΦ z).1 := by
    rw [eqToHom_app]
    have key : ∀ {A B : ChainFibre k H X (otherOperation ρ h)} (e : A = B),
        eqToHom (congrArg Subtype.val e) = (eqToHom e).1 := by
      rintro _ _ rfl
      rfl
    exact key (CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor hΦ) z)
  refine ⟨Φ, hΦ, φ, ψ, fun z => ?_, fun z => ?_⟩
  · rw [← he]
    exact NatTrans.congr_app hφ z
  · rw [← he]
    exact NatTrans.congr_app hψ z

namespace StepInsertion

variable {hL hf hf'} (J : StepInsertion hL hf hf') {z z' : (rootPairs hL ρ).obj}

variable (hρ : ∃ E : RootSet ρ, ∀ E', E' = E) (χ : J.functor.obj z ⟶ J.functor.obj z')
  (n : (localForget hL ρ).obj z.fst ⟶ (localForget hL ρ).obj z'.fst)
  (hχ : forgetMap χ ≫ toReadPairs J.forget_eq z' = toReadPairs J.forget_eq z ≫
    (readFibre chainBase_exists_lift chainBase_existsUnique_factor r).map n)

include hH hs hρ hχ in
/-- Maps of the first roots. -/
theorem existsUnique_fst : ∃! u : z.fst ⟶ z'.fst, forgetMap u = n ∧
    J.union.app z ≫ ((localTransport hL o).map u).1 = χ.1 ≫ J.union.app z' := by
  obtain ⟨D₁, D₂, D₃, S, E, E', hD, -, hE, -⟩ := hs.exists_runs
  exact existsUnique_hom_of_read hH (hR' := existsUnique_factor_of_leftFibrations hL) hρ ⟨E, hE⟩ hf
    n (J.union_chain z) (J.union_chain z') χ.1 (congrArg Subtype.val hχ)

include hH hs hρ hχ in
/-- Maps of the second roots. -/
theorem existsUnique_snd : ∃! u : z.snd ⟶ z'.snd, forgetMap u = z.iso.inv ≫ n ≫ z'.iso.hom ∧
    J.kept.app z ≫ ((localTransport hL o').map u).1 = χ.1 ≫ J.kept.app z' := by
  obtain ⟨D₁, D₂, D₃, S, E, E', hD, -, -, hE', -⟩ := hs.exists_runs
  let R := readFibre (chainBase_exists_lift (H := H) (X := X)) chainBase_existsUnique_factor r
  refine existsUnique_hom_of_read hH (hR' := existsUnique_factor_of_leftFibrations hL) hρ
    ⟨E', hE'⟩ hf' _ (i := (toReadPairs J.forget_eq z ≫ R.map z.iso.hom).1)
    (j := (toReadPairs J.forget_eq z' ≫ R.map z'.iso.hom).1)
    ((J.kept_chain z).trans (Category.assoc _ _ _).symm)
    ((J.kept_chain z').trans (Category.assoc _ _ _).symm) χ.1 (congrArg Subtype.val
      (a₁ := forgetMap χ ≫ toReadPairs J.forget_eq z' ≫ R.map z'.iso.hom)
      (a₂ := (toReadPairs J.forget_eq z ≫ R.map z.iso.hom) ≫ R.map (z.iso.inv ≫ n ≫ z'.iso.hom)) ?_)
  exact comp_map_conj R.toFunctor hχ z.iso z'.iso

omit χ n hχ
include hH hs hρ

/-- **Reading chains with two roots over two steps is fully faithful.** -/
theorem bijective_map (hr : ∀ m, ∃ n, r.node n = m) (z z' : (rootPairs hL ρ).obj) :
    Function.Bijective (J.functor.map : (z ⟶ z') → _) := by
  let F := localForget hL ρ
  have hR (χ : J.functor.obj z ⟶ J.functor.obj z') := existsUnique_comp_map
    (bijective_map_readFibre (chainBase_exists_lift (H := H) (X := X)) chainBase_existsUnique_factor
      r hr (F.obj z.fst) (F.obj z'.fst)) (J.isIso_toReadPairs z) (toReadPairs J.forget_eq z')
    (forgetMap χ)
  constructor
  · intro m m' e
    have h₁ := J.toReadPairs_naturality m
    have h₂ : F.map m.fst = F.map m'.fst := (hR (J.functor.map m)).unique h₁
      ((congrArg (fun χ => forgetMap χ ≫ _) e).trans (J.toReadPairs_naturality m'))
    have w (m : z ⟶ z') : F.map m.snd = z.iso.inv ≫ F.map m.fst ≫ z'.iso.hom :=
      (Iso.eq_inv_comp z.iso).2 m.w.symm
    have e' : (J.functor.map m).1 = (J.functor.map m').1 := congrArg Subtype.val e
    refine FiberProductPoint.Hom.ext ((J.existsUnique_fst hH hs hρ _ _ h₁).unique
      ⟨rfl, (J.union.naturality m).symm⟩ ⟨h₂.symm, ?_⟩)
      ((J.existsUnique_snd hH hs hρ _ _ h₁).unique ⟨w m, (J.kept.naturality m).symm⟩
        ⟨(w m').trans (congrArg (fun n => z.iso.inv ≫ n ≫ z'.iso.hom) h₂.symm), ?_⟩)
    · exact (J.union.naturality m').symm.trans (congrArg (· ≫ J.union.app z') e'.symm)
    · exact (J.kept.naturality m').symm.trans (congrArg (· ≫ J.kept.app z') e'.symm)
  · intro χ
    obtain ⟨n, hχ, hn⟩ := hR χ
    obtain ⟨u, ⟨hu, hu'⟩, -⟩ := J.existsUnique_fst hH hs hρ χ n hχ
    obtain ⟨v, ⟨hv, hv'⟩, -⟩ := J.existsUnique_snd hH hs hρ χ n hχ
    let m : z ⟶ z' := ⟨u, v, (congrArg (· ≫ z'.iso.hom) hu).trans
      ((congrArg (z.iso.hom ≫ ·) hv).trans (z.iso.hom_inv_id_assoc _)).symm⟩
    have hm : forgetMap (J.functor.map m) = forgetMap χ :=
      eq_of_comp_isIso (J.isIso_toReadPairs z') ((J.toReadPairs_naturality m).trans
        ((congrArg (fun n => toReadPairs J.forget_eq z ≫ (readFibre chainBase_exists_lift
          chainBase_existsUnique_factor r).map n) hu).trans hχ.symm))
    exact ⟨m, Subtype.ext ((existsUnique_hom_of_isMapOver hH hs
      ((RootedChainPoint.toChain k H X).map χ.1) (J.isMapOver_union z') (J.isMapOver_kept z')
      ((RootedChainPoint.toChain k H X).map_comp χ.1 (J.union.app z'))
      ((RootedChainPoint.toChain k H X).map_comp χ.1 (J.kept.app z'))).unique
        ⟨congrArg Subtype.val hm, (J.union.naturality m).trans hu',
          (J.kept.naturality m).trans hv'⟩ ⟨rfl, rfl, rfl⟩)⟩

end StepInsertion

end SatakeTheory

end
