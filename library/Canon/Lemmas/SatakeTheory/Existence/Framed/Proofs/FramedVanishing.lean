import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumFunctors
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementCrystals
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedEquivalences
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedLocus
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalVanishing
import Canon.Lemmas.SatakeTheory.Existence.Values.ClopenLoci
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity

/-!
# Joining a value keeps vanishing on framed chains

Consider the framed chains over an operation without a frame, and those where two labels have
disjoint points.  Transport of chains keeps these sets, and reflects them along maps that keep the
steps and the labels.  So a sheaf over one colour whose crystal vanishes on them keeps this property
when a value is joined to it.

## Main definitions and results

* `SatakeTheory.framedOff`: the set of framed chains.
* `SatakeTheory.framedTransport_mem_framedOff`, `SatakeTheory.mem_framedOff_of_framedTransport`:
  transport.
* `SatakeTheory.mem_zeroCrystals_framedOff`: joining a value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke
  LanglandsStatement.FactorisationOperation FactorisationOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory.OneLabel (Crystals crystalPullback ZeroOver mem_zeroCrystals_iff)

namespace SatakeTheory

/-- Points are disjoint exactly when they are so after an isomorphism of algebras. -/
theorem liesOffGraphs_iff_of_isIso {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {R R' : CommAlgCat.{u} k} {p q : testScheme R ⟶ X} {p' q' : testScheme R' ⟶ X} {φ : R ⟶ R'}
    (hφ : IsIso φ) (hp : testHom φ ≫ p = p') (hq : testHom φ ≫ q = q') :
    LiesOffGraphs (fun _ : PUnit.{1} => p.left) (𝟙 _) q.left ↔
      LiesOffGraphs (fun _ : PUnit.{1} => p'.left) (𝟙 _) q'.left := by
  subst hp hq
  refine ⟨fun h => LiesOffGraphs.restrict h (testHom φ).left, fun h => ?_⟩
  have e (p : testScheme R ⟶ X) : (testHom (inv φ)).left ≫ (testHom φ ≫ p).left = p.left :=
    congrArg (·.left) (LanglandsSpectral.testHom_inv_comp φ p)
  have h' := LiesOffGraphs.restrict h (testHom (inv φ)).left
  rwa [e, e] at h'

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)

/-- Chains with a frame after transport have one before. -/
theorem mem_framedLocus_of_elementTransport {b : (framedFibre hL ρ).obj}
    (hb : (elementTransport hL (startFrames k H X) o).obj b ∈ framedLocus hL σ) :
    b ∈ framedLocus hL ρ := by
  obtain ⟨s, hs⟩ := hb
  let t := transportHom (elementBase (startFrames k H X)) (exists_isHomLift_of_leftFibrations
    (leftFibrations_elementBase hL _)) o b
  have ht : pushFrame t.1.chain b.1.2.down = some s := congrArg ULift.down (t.2.trans hs)
  rcases hb' : b.1.2.down with _ | s'
  · exact absurd ((congrArg (pushFrame t.1.chain) hb').symm.trans ht) (Option.some_ne_none s).symm
  · exact ⟨s', ULift.ext _ _ hb'⟩

/-- Transport of a framed chain along a map of operations lies over the map. -/
theorem isMapOver_framedTransport (b : (framedFibre hL ρ).obj) :
    IsMapOver (RootedChainPoint.toBase k H X) o
      (transportHom (elementBase (startFrames k H X)) (exists_isHomLift_of_leftFibrations
        (leftFibrations_elementBase hL _)) o b).1 :=
  isMapOver_transportHom (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL _)) o b

variable {o} in
/-- Transport along maps that keep the steps and the labels keeps frames. -/
theorem elementTransport_mem_framedLocus (ho : KeepsFrames o) {b : (framedFibre hL ρ).obj}
    (hb : b ∈ framedLocus hL ρ) :
    (elementTransport hL (startFrames k H X) o).obj b ∈ framedLocus hL σ := by
  let t := transportHom (elementBase (startFrames k H X)) (exists_isHomLift_of_leftFibrations
    (leftFibrations_elementBase hL _)) o b
  obtain ⟨s, hs⟩ := hb
  rcases h : ((elementTransport hL (startFrames k H X) o).obj b).1.2.down with _ | s'
  · have := (bijective_startFrames_map ho (isMapOver_framedTransport hL o b)).1
      (a₁ := b.1.2) (a₂ := ⟨none⟩) (t.2.trans (ULift.ext _ _ h))
    exact absurd (congrArg ULift.down (hs.symm.trans this)) (Option.some_ne_none s)
  · exact ⟨s', ULift.ext _ _ h⟩

variable (ρ) in
/-- **The framed chains without a frame, and those where two labels have disjoint points.** -/
@[reducible] def framedOff (i j : Label ρ) : Set (framedFibre hL ρ).obj :=
  {a | Nontrivial ((framedFibre hL ρ).p.obj a) → a ∉ framedLocus hL ρ} ∪
    {a | (labelledPoints hL ρ).IsDisjoint i j ((elementForget hL _ ρ).obj a)}

/-- **Labels of a transported chain** are disjoint exactly when their images are. -/
theorem isDisjoint_framedTransport_iff {b : (framedFibre hL ρ).obj} {i j : Label σ} :
    (labelledPoints hL σ).IsDisjoint i j
        ((elementForget hL _ σ).obj ((elementTransport hL (startFrames k H X) o).obj b)) ↔
      (labelledPoints hL ρ).IsDisjoint (labelMap o i) (labelMap o j)
        ((elementForget hL _ ρ).obj b) := by
  have hm := isMapOver_framedTransport hL o b
  have h := labelPoint_of_isMapOver hL (a := (elementForget hL _ ρ).obj b)
    (b := (elementForget hL _ σ).obj ((elementTransport hL (startFrames k H X) o).obj b)) hm
  exact (liesOffGraphs_iff_of_isIso (isIso_map_of_isMapOver hm) (h i) (h j)).symm

/-- **Transport keeps these sets.** -/
theorem framedTransport_mem_framedOff {b : (framedFibre hL ρ).obj} {i j : Label σ}
    (hb : b ∈ framedOff hL ρ (labelMap o i) (labelMap o j)) :
    (elementTransport hL (startFrames k H X) o).obj b ∈ framedOff hL σ i j :=
  hb.imp (fun h ht hb => h ((congrArg (fun R : CommAlgCat.{u} k => Nontrivial R)
      ((elementTransport hL (startFrames k H X) o).w_obj b)).mp ht)
        (mem_framedLocus_of_elementTransport hL o hb))
    (isDisjoint_framedTransport_iff hL o).2

variable {o} in
/-- **Transport along maps that keep the steps and the labels reflects them.** -/
theorem mem_framedOff_of_framedTransport (ho : KeepsFrames o) {b : (framedFibre hL ρ).obj}
    {i j : Label σ}
    (hb : (elementTransport hL (startFrames k H X) o).obj b ∈ framedOff hL σ i j) :
    b ∈ framedOff hL ρ (labelMap o i) (labelMap o j) :=
  hb.imp (fun h ht hb => h ((congrArg (fun R : CommAlgCat.{u} k => Nontrivial R)
      ((elementTransport hL (startFrames k H X) o).w_obj b)).mpr ht)
        (elementTransport_mem_framedLocus hL ho hb))
    (isDisjoint_framedTransport_iff hL o).1

/-- Maps of framed chains keep these sets. -/
theorem mem_framedOff_of_hom {i j : Label ρ} {a b : (framedFibre hL ρ).obj} (φ : a ⟶ b)
    (ha : a ∈ framedOff hL ρ i j) : b ∈ framedOff hL ρ i j :=
  ha.imp (fun h _ hb => h ((framedFibre hL ρ).p.map φ).hom.toRingHom.domain_nontrivial
    ((mem_framedLocus_iff_of_hom hL φ).2 hb)) fun h => h.of_hom ((elementForget hL _ ρ).map φ)

/-- Transport of crystals on chains with an element keeps vanishing. -/
theorem elementCrystal_mem_zeroCrystals [CharZero k]
    {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)}
    [InnerFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F))]
    (hq : IsCoCartesianFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F)))
    {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Z.index.card} {b : Fin Y.index.card}
    (hb : InfinityCat.positionMap FactorisationOperad.toFinPtd f b = some r)
    (hA : ∀ r, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (elementTransport hL F (toOutputIdentity r f))))
    {S O : Set (elementFibre hL F (colourIdentity Z r)).obj} (h : CutOut _ S O)
    {O' : Set (elementFibre hL F (colourIdentity Y b)).obj}
    (hO : ∀ y, (elementTransport hL F (toOutputIdentity r f)).obj y ∈ O →
      (elementTransport hL F (toInputIdentity hb)).obj y ∈ O')
    {B : StableHomotopy (isStableCategory_fibreQCat (elementOperation F) (elementAlgebras F) Y)}
    (hB : (elementCrystal hL F Y b).app _ B.as.as ∈ zeroCrystals _ O') :
    (elementCrystal hL F Z r).app _ ((sheafTransport hq f).obj B).as.as ∈ zeroCrystals _ O :=
  OperationFibre.mem_zeroCrystals_sheafTransport
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F))
    (isPullback_elementChains F) (leftFibrations_elementPoints hL F) hq hb hA h hO hB

end Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- These sets are complements of cut-out loci. -/
theorem exists_cutOut_framedOff {ρ : FactorisationOperation.{u + 1}} (i j : Label ρ) :
    ∃ S, CutOut (framedFibre hL ρ) S (framedOff hL ρ i j) :=
  ⟨_, cutOut_inter (mem_framedLocus_iff_of_hom hL)
    (((labelledPoints hL ρ).cutOut i j).preimage (elementForget hL _ ρ))⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {d : FactorisationColour.{u + 1}}
  [InnerFibration (datumSheaves.proj (framedSpace k H X).hom)]

include hH

/-- The kept member of a pair vanishes where the sheaf without the other one does. -/
theorem keptCrystal_mem_zeroCrystals
    (hq : IsCoCartesianFibration (datumSheaves.proj (framedSpace k H X).hom)) (i j : d.Label) {B N}
    {φ : (fibreHo (datumSheaves.proj (framedSpace k H X).hom) (addStep (single d))).obj B ⟶
      (fibreHo (datumSheaves.proj (framedSpace k H X).hom) (single d)).obj N}
    (hφ : (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)).IsStronglyCocartesian
      (SatakeTheory.positionMap (addStep (single d)) (keptStep (single d) (0 : Fin 1))) φ)
    (hN : (elementCrystal hL (startFrames k H X) (single d) (0 : Fin 1)).app _ N.as.as ∈
      zeroCrystals _ (framedOff hL (identity d) i j)) :
    (elementCrystal hL (startFrames k H X) (addStep (single d))
      (keptStep (single d) (0 : Fin 1))).app _ B.as.as ∈ zeroCrystals _ (framedOff hL
        (colourIdentity (addStep (single d)) (keptStep (single d) (0 : Fin 1))) i j) := by
  let Y := addStep (single d)
  let κ : Fin Y.index.card := keptStep (single d) (0 : Fin 1)
  let p : Y ⟶ single d := SatakeTheory.positionMap Y κ
  have hb (i : Fin Y.index.card) :
      InfinityCat.positionMap FactorisationOperad.toFinPtd p i = some (0 : Fin 1) ↔ i = κ :=
    index_positionMap
  have hp : KeepsColours p := keepsColours_positionMap Y κ
  let o₁ := toOutputIdentity (0 : Fin 1) p
  let o₂ := toInputIdentity ((hb κ).2 rfl)
  have h₂ : KeepsColours o₂.pre := keepsColours_id _
  have h₂' : KeepsColours o₂.post := hp
  have hout (r : Fin 1) : Prestack.IsPointwiseEquivalence (deRhamMap
      (elementTransport hL (startFrames k H X) (toOutputIdentity (r : Fin 1) p))) :=
    isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
      isEquivalence_fiber_framedTransport hL hH (o := toOutputIdentity r p) hp (keepsColours_id _) R
  obtain ⟨e⟩ := OperationFibre.nonempty_transportPullback_iso
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL _))
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ (leftFibrations_elementBase hL _))
    (isPullback_elementChains _) (leftFibrations_elementPoints hL _) hq (Y := Y) (Z := single d)
    (f := p) (b := κ) (r := (0 : Fin 1)) hb hout hφ
  let M : Crystals (framedFibre hL (identity d)) :=
    hoObj ((elementCrystal hL (startFrames k H X) (single d) (0 : Fin 1)).app _ N.as.as)
  let K : Crystals (framedFibre hL (colourIdentity Y κ)) :=
    hoObj ((elementCrystal hL (startFrames k H X) Y κ).app _ B.as.as)
  have e' : (crystalPullback (elementTransport hL _ o₁)).obj M ≅
    (crystalPullback (elementTransport hL _ o₂)).obj K :=
      eqToIso (Functor.congr_obj (by rfl) M) ≪≫ e ≪≫ eqToIso (Functor.congr_obj (by rfl) K)
  have hcov : CoversLocus (elementTransport hL (startFrames k H X) o₂) Set.univ :=
    coversLocus_of_iso (fun _ => trivial) fun a _ => by
      obtain ⟨b, ⟨i⟩⟩ := (isEquivalence_fiber_framedTransport hL hH h₂ h₂'
        ((framedFibre hL _).p.obj a)).essSurj.mem_essImage
          (Functor.Fiber.mk (p := (framedFibre hL _).p) rfl)
      exact ⟨b.1, ⟨Functor.Fiber.fiberInclusion.mapIso i.symm⟩⟩
  have hO (b) (hb : (elementTransport hL (startFrames k H X) o₂).obj b ∈
      framedOff hL (colourIdentity Y κ) i j) :
      (elementTransport hL (startFrames k H X) o₁).obj b ∈ framedOff hL (identity d) i j := by
    have h₃ : b ∈ framedOff hL ⟨Y, single d, p, (0 : Fin 1)⟩ i j :=
      mem_framedOff_of_framedTransport hL (keepsFrames_of_keepsColours h₂ h₂') hb
    exact framedTransport_mem_framedOff hL o₁ h₃
  have hM : ZeroOver (framedOff hL (identity d) i j) M := (mem_zeroCrystals_iff (M := M)).1 hN
  exact (mem_zeroCrystals_iff (M := K)).2
    (ZeroOver.of_pullback_iso hcov (mem_framedOff_of_hom hL) e' hO hM)

/-- **Joining a value keeps vanishing** on the framed chains without a frame and on those where two
labels have disjoint points. -/
theorem mem_zeroCrystals_framedOff {C : Type*} [Category* C] [MonoidalCategory C]
    {F : OneLabelFunctor C (indexFunctor (datumSheaves.proj (framedSpace k H X).hom))}
    {hP : HasTuples _} (hd : d.isHecke = true) {l : d.Label} {o : Equiv.Perm (Fin 2)}
    (i j : d.Label) {N J} {V : C}
    {φ : F.add hP ((fibreHo (datumSheaves.proj (framedSpace k H X).hom) (single d)).obj N) V ⟶
      (fibreHo (datumSheaves.proj (framedSpace k H X).hom) (single d)).obj J}
    (hφ : (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)).IsStronglyCocartesian
      (attachStep hd l o) φ)
    (hN : ((elementCrystalHo hL (startFrames k H X) (single d) (0 : Fin 1)).obj N).as.as ∈
      zeroCrystals _ (framedOff hL (identity d) i j)) :
    ((elementCrystalHo hL (startFrames k H X) (single d) (0 : Fin 1)).obj J).as.as ∈
      zeroCrystals _ (framedOff hL (identity d) i j) := by
  have hq := (isChainDatum_framedSpace k H X).isCoCartesianFibration hH
  obtain ⟨B, ψ, hψ, ⟨e⟩⟩ := exists_sheafTransport_attachStep hq hd hφ
  have hB := keptCrystal_mem_zeroCrystals hL hH hq i j hψ hN
  let Y := addStep (single d)
  let κ : Fin Y.index.card := keptStep (single d) (0 : Fin 1)
  let f : Y ⟶ single d := attachStep hd l o
  have hκ : InfinityCat.positionMap FactorisationOperad.toFinPtd f κ = some (0 : Fin 1) := rfl
  let o₁ := toOutputIdentity (0 : Fin 1) f
  let o₂ := toInputIdentity hκ
  have hO (b) (hb : (elementTransport hL (startFrames k H X) o₁).obj b ∈
      framedOff hL (identity d) i j) :
      (elementTransport hL (startFrames k H X) o₂).obj b ∈
        framedOff hL (colourIdentity Y κ) i j := by
    have h₃ : b ∈ framedOff hL ⟨Y, single d, f, (0 : Fin 1)⟩ i j :=
      mem_framedOff_of_framedTransport hL (keepsFrames_of_post_eq_id o₁ rfl) hb
    exact framedTransport_mem_framedOff hL o₂ h₃
  obtain ⟨S, hS⟩ := exists_cutOut_framedOff hL (ρ := identity d) i j
  have hJ := elementCrystal_mem_zeroCrystals hL hq hκ
    (fun r => isUniversallyLeftAdjointable_framedTransport hL hH f r) hS hO hB
  let G := elementCrystal hL (startFrames k H X) (single d) (0 : Fin 1)
  let M : Crystals (framedFibre hL (identity d)) := hoObj (G.app _ J.as.as)
  let M' : Crystals (framedFibre hL (identity d)) :=
    hoObj (G.app _ ((sheafTransport hq f).obj B).as.as)
  have e' : M ≅ M' := (hoFunctor.map G).toFunctor.mapIso e
  exact (mem_zeroCrystals_iff (M := M)).2 fun y hy n =>
    (forall_homologyVanishes_iff_of_hoObj_iso e' y n).2
      ((mem_zeroCrystals_iff (M := M')).1 hJ y hy n)

end SatakeTheory

end
