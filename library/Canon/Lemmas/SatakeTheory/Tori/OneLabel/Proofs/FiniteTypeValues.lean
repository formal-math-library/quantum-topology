import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.TimesGmPresentable
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Chains of finite type

A chain with roots comes from one over a subalgebra of finite type, whose bundles have the same
degrees.  A D-module vanishes along a morphism when it does at points that map to the images of
those over reduced algebras.

## Main results

* `SatakeTheory.Tori.exists_descended_rootedChain`: chains with roots descend with the chains.
* `SatakeTheory.Tori.HasDegrees.of_injective`: degrees descend.
* `SatakeTheory.Tori.isZero_obj_of_isReduced`: D-modules that vanish along a morphism.
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands LanglandsTheory.Hecke SatakeTheory.OneLabel
open DerivedGeometry.Prestack (sheafPullback qcohHo)

noncomputable section

namespace SatakeTheory.Tori

section Roots

variable {k : Type u} [CommRing k]

/-- **Finitely many square roots descend together**, along a point that descends. -/
theorem exists_descended_roots {Z : ClassicalPrestack k} {I : Type*} [Finite I]
    {L : I → StackLine Z} {x v : Z.obj} (R : ∀ i, RootAt (L i) x) (χ : v ⟶ x)
    (hv : Algebra.FiniteType k (Z.p.obj v)) :
    ∃ (a : Z.obj) (φ : a ⟶ x), Algebra.FiniteType k (Z.p.obj a) ∧
      ∀ i, ∃ (Q : RootAt (L i) a) (u : Q.point ⟶ (R i).point), u.point = φ := by
  classical
  have := Fintype.ofFinite I
  suffices H : ∀ s : Finset I, ∃ (a : Z.obj) (φ : a ⟶ x), Algebra.FiniteType k (Z.p.obj a) ∧
      ∀ i ∈ s, ∃ (Q : RootAt (L i) a) (u : Q.point ⟶ (R i).point), u.point = φ by
    obtain ⟨a, φ, ha, h⟩ := H Finset.univ
    exact ⟨a, φ, ha, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v, χ, hv, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert j s _ ih =>
    obtain ⟨a, φ, ha, h⟩ := ih
    have : Module.Invertible (Z.p.obj x) (R j).root := (R j).invertible
    obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule (Z.p.obj x) (R j).root).FG)
    obtain ⟨V, μ, g, hV, -, hg, -⟩ := (R j).point.exists_descend_families φ ha T T hT hT
    refine ⟨V.point, μ.point, hV, fun i hi => ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact ⟨⟨V.root, V.invertible, V.square, V.square_surjective⟩, μ, rfl⟩
    obtain ⟨Q, u, hu⟩ := h i hi
    obtain ⟨N, hN, sq, hs, n, hn⟩ := exists_squareRootPoint_push Q.point g
    obtain ⟨w, ⟨hw, -⟩, -⟩ := existsUnique_pointFactor n u μ.point
      ((congrArg (· ≫ μ.point) hn).trans (hg.trans hu.symm))
    exact ⟨⟨N, hN, sq, hs⟩, w, hw⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}}

/-- **Chains with roots descend** with the chains, to subalgebras of finite type. -/
theorem exists_descended_rootedChain (x : (rootedCurveFibre L ρ).obj) {v : (curveFibre X G ρ).obj}
    (χ : v ⟶ (forgetCurveRoots L ρ).obj x)
    (hv : Algebra.FiniteType k ((curveFibre X G ρ).p.obj v)) :
    ∃ (a : (rootedCurveFibre L ρ).obj) (φ : a ⟶ x),
      Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj a) ∧
        Function.Injective ((rootedCurveFibre L ρ).p.map φ) := by
  have : Finite (GlobalNode ρ) := Finite.of_injective (fun n => (n.inputs, n.punctured))
    fun a b h => GlobalNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let y := (forgetCurveRoots L ρ).obj x
  let P (D : GlobalCut ρ) := x.1.rootPoint (cutAt y D)
  let P' (D : GlobalCut ρ) : RootAt (L.pullback (cutFunctor D)) y :=
    ⟨(P D).root, (P D).invertible, (P D).square, (P D).square_surjective⟩
  obtain ⟨a, φ, ha, h⟩ := exists_descended_roots P' χ hv
  choose Q u hu using h
  let R (D : GlobalCut ρ) : RootAt L ((cutFunctor D).obj a) :=
    ⟨(Q D).root, (Q D).invertible, (Q D).square, (Q D).square_surjective⟩
  have h' (D : GlobalCut ρ) : ∃ w : (withRoots a R).1.rootPoint (cutAt a D) ⟶ P D,
      w.point = (cutFunctor D).map φ := by
    obtain ⟨m, hm⟩ := exists_withRootsHom a R D
    obtain ⟨n, hn, -⟩ := exists_squareRootPoint_hom (P := (R D).point) (Q := P D)
      ((cutFunctor D).map φ) (u D).root (fun r z => hu D ▸ (u D).root_smul r z)
      fun z z' => hu D ▸ (u D).map_square z z'
    obtain ⟨w, ⟨hw, -⟩, -⟩ := existsUnique_pointFactor m n ((cutFunctor D).map φ)
      ((congrArg (· ≫ (cutFunctor D).map φ) hm).trans ((Category.id_comp _).trans hn.symm))
    exact ⟨w, hw⟩
  choose w hw using h'
  obtain ⟨χ', -⟩ := exists_rootHom_eq (a := withRoots a R) (b := x) φ w hw
  have : Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj (withRoots a R)) := ha
  obtain ⟨a', φ', -, ha', hφ', -⟩ := ReducedPoints.exists_injective_factor _ χ'
  exact ⟨a', φ', ha', hφ'⟩

end Roots

/-- A D-module vanishes along a morphism if the images of the points over reduced algebras receive
morphisms from points where it vanishes. -/
theorem isZero_obj_of_isReduced {k : Type u} [Field k] [CharZero k] {V W : ClassicalPrestack k}
    {M : qcohHo.obj (op (deRham W))} (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (h : ∀ v : V.obj, IsReduced (V.p.obj v) → ∃ w : W.obj, Nonempty (w ⟶ G.obj v) ∧
      IsZero ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op w))))).obj M)) :
    IsZero ((sheafPullback (deRhamMap G)).obj M) := by
  let P : ObjectProperty V.obj := fun v => ∃ w : W.obj, Nonempty (w ⟶ G.obj v) ∧
    IsZero ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op w))))).obj M)
  have hP : ∀ {a b : V.obj}, (a ⟶ b) → P a → P b := fun m ⟨w, ⟨s⟩, hw⟩ => ⟨w, ⟨s ≫ G.map m⟩, hw⟩
  have hE := isEquivalence_dmodPullback_restrictPointsι_of_isReduced hP fun x hx p => by
    obtain ⟨y, m, -, hm⟩ := holdsSmoothLocally_true x p
    exact ⟨y, m, hP m (h x hx), hm⟩
  refine isZero_of_isZero_obj_sheafPullback (q := restrictPointsι V P hP)
    (fun _ _ e he => hE.isInvertibleEdge_of_map e he) ?_
  have key := isZero_obj_of_holdsSmoothLocally (A := M) ((restrictPointsι V P hP).comp G)
    holdsSmoothLocally_true fun ⟨v, w, ⟨s⟩, hw⟩ _ _ => by
      let S : (elementsPrestack W (coyoneda.obj (op (G.obj v)))).toBasedCategory ⥤ᵇ
          (elementsPrestack W (coyoneda.obj (op w))).toBasedCategory :=
        ⟨CategoryOfElements.map (coyoneda.map s.op), rfl⟩
      exact (congrArg (fun F => IsZero (F.obj M)) (sheafPullback_deRhamMap_comp S
        (elementsProj W (coyoneda.obj (op w))))).mpr (isZero_obj_sheafPullback (deRhamMap S) hw)
  rwa [sheafPullback_deRhamMap_comp] at key

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- A bundle has the degrees of its inverse image along an injective map of algebras. -/
theorem HasDegrees.of_injective {ι : Type*} {χ : ι → (AddMonoidAlgebra k ℤ →ₐc[k] H)} {d : ι → ℤ}
    {P Q : BunPoint X (hopfGroup k H)} (m : P ⟶ Q)
    (hm : Function.Injective ((bunStack X (hopfGroup k H)).p.map m)) (h : HasDegrees χ d Q) :
    HasDegrees χ d P := fun i =>
  have := ((bunCharacter X (χ i)).isHomLift_iff ((bunStack X (hopfGroup k H)).p.map m) m).2
    (IsHomLift.map _ m)
  hasFibreDegree_of_injective ((bunCharacter X (χ i)).map m)
    (ReducedPoints.injective_map_of_isHomLift (picardPrestack X) _ ((bunCharacter X (χ i)).map m)
      hm) (h i)

end SatakeTheory.Tori

end
