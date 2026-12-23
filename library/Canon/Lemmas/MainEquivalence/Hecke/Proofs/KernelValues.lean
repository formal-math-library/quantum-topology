import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActionClass
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GrassmannianChains
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WindowValues

/-!
# The kernel of a Hecke colour at a chain

The kernel by which a Hecke colour acts is a crystal on the chains of its action, and comes from the
affine Grassmannian.  At a chain that changes its last bundle by a loop `g` its value is, smooth
locally, that of a crystal on the lattice ambient at the loop `g⁻¹`.

## Main results

* `SatakeTheory.MainEquivalence.exists_kernel_slicePoint`: the value at a chain.
* `SatakeTheory.MainEquivalence.isZero_kernel_slicePoint`: it is zero if the loop avoids the level.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)
open LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- Smooth images of the image of a point under a morphism of prestacks come from images of it. -/
theorem exists_smooth_of_obj {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
    (Φ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory) {R : ObjectProperty Q.obj}
    (hR : ∀ {a b : Q.obj}, (a ⟶ b) → R a → R b) {x : P.obj}
    (h : ∀ p : PrimeSpectrum (Q.p.obj (Φ.obj x)), ∃ (y : Q.obj) (m : Φ.obj x ⟶ y), R y ∧
      (Q.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom))
    (p : PrimeSpectrum (P.p.obj x)) : ∃ (z : P.obj) (n : x ⟶ z), R (Φ.obj z) ∧
      (P.p.map n).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map n).hom.toRingHom) := by
  have e : Q.p.obj (Φ.obj x) = P.p.obj x := Φ.w_obj x
  obtain ⟨y, m, hy, hm, hp⟩ := h (PrimeSpectrum.comap (eqToHom e).hom.toRingHom p)
  obtain ⟨hs, q, rfl⟩ := smooth_eqToHom_comp e.symm rfl hm hp
  obtain ⟨z, n, e', hn, hs', hq⟩ := OneLabel.exists_smooth_map x _ hs q
  refine ⟨z, n, ?_, hs', hq⟩
  obtain ⟨χ, -⟩ := Q.existsUnique_factor m (Φ.map n) (eqToHom (e'.trans (Φ.w_obj z).symm)) <| by
    rw [show Q.p.map (Φ.map n) = eqToHom e ≫ P.p.map n ≫ eqToHom (Φ.w_obj z).symm from
      CategoryTheory.Functor.congr_hom Φ.w n, hn]
    simp
  exact hR χ hy

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}
  {A B C : CommAlgCat.{u} k}

/-- The level of the image of a loop along a composite. -/
theorem hasLevel_map_comp_iff (f : A ⟶ B) (φ : B ⟶ C) (g : LoopGroup k H A) :
    OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map (f ≫ φ) g) ↔
      OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map φ ((loopGroupPresheaf k H).map f g)) :=
  iff_of_eq (congrArg (OneLabel.HasLevel ρ N)
    (Functor.map_comp_apply (loopGroupPresheaf k H) f φ g))

/-- The level of the inverse loop. -/
theorem hasLevel_map_inv_iff (φ : A ⟶ B) (g : LoopGroup k H A) :
    OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map φ g⁻¹) ↔
      OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map φ g) := by
  have e : (loopGroupPresheaf k H).map φ g⁻¹ =
      (HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g)⁻¹ :=
    map_inv (HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom)) g
  rw [e]
  change _ ∧ _ ↔ _ ∧ _
  rw [inv_inv]
  exact and_comm

variable [Algebra.FinitePresentation k H]

/-- The point of the ambient of the class of a loop. -/
theorem classWindow_eq_loopPointOver {c : (torsorGrassmannian (hopfGroup k H)).obj A}
    (hc : IsLoopClass ρ N c) {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ N g)
    (h : loopTorsorClass k H A g = c) : classWindow hc = loopPointOver hg :=
  Over.OverMorphism.ext (classWindow_left hc hg h)

/-- A point whose class is that of a loop avoids a level if the loop does. -/
theorem mem_avoiding_level_iff {P : ClassicalPrestack k} (C : NaturalClass H P) {a : P.obj}
    {g : LoopGroup k H (P.p.obj a)} (h : C.cls a = loopTorsorClass k H _ g) :
    a ∈ avoiding P {b | C.level ρ N b} ↔ ∀ {S : CommAlgCat.{u} k} (φ : P.p.obj a ⟶ S),
      Nontrivial S → ¬ OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map φ g) := by
  have key {b : P.obj} (f : a ⟶ b) : C.level ρ N b ↔
      OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map (P.p.map f) g) := by
    rw [NaturalClass.level, ← C.map_cls f, h, OneLabel.map_loopTorsorClass,
      isLoopClass_loopTorsorClass]
    rfl
  refine ⟨fun ha S φ hS hφ => ?_, fun ha b f hb hbS => ha _ hb ((key f).1 hbS)⟩
  obtain ⟨b, f, hf⟩ := P.exists_lift a φ
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ f hf
  obtain rfl : φ = P.p.map f := by
    rw [@IsHomLift.fac' _ _ _ _ P.p _ _ _ _ φ f hf]
    simp
  exact ha b f hS ((key f).2 hφ)

end Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

omit [IsAlgClosed k] [CharZero k] in
/-- The map of algebras of a map of chains, on the discs. -/
theorem crossDisc_map_comp_w {c c' : (actionFibre L e).obj} (f : c ⟶ c') :
    (crossDisc hG c).chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG f)) ≫
      eqToHom (((chainColour hG e).comp (discChain hL hG s)).w_obj c') =
        (actionFibre L e).p.map f := by
  have h₁ : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain f.1) ≫ (crossDisc hG c').chain.map =
      (crossDisc hG c).chain.map ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG f)) :=
    congrArg (fun x => x.map) (crossDisc_chain_naturality hG f)
  obtain ⟨h, hc⟩ := exists_map_crossDisc hG c'
  rw [hc] at h₁
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _) h₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))))

variable [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {b : (squareRootGerbe L).obj} {x : testScheme ((squareRootGerbeProj L).obj b).algebra ⟶ X}
  (τ : PointSection ((squareRootGerbeProj L).obj b) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
  {ρ : MatrixRealisation k H} {N : ℕ} (K : SchemeCrystals (ρ.latticeAmbient N k))
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (hρ : IsSelfDual ρ)

section Under

variable {c : (actionFibre L e).obj} {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj c}
  (hm : actingPoint c = testHom ((squareRootGerbeProj L).map m).map ≫ x)
  {g : LoopGroup k H c.1.chain.algebra}
  (hc : openClass hV ht (isLabelIn_actionPoint hG τ hx hm) =
    loopTorsorClass k H _ ((loopGroupPresheaf k H).map (crossDisc hG c).chain.map g))

include hc

/-- **The value of the kernel at a chain** with a section of its first bundle on the disc. -/
theorem exists_kernelValue
    (i : (hoPullback (windowChains hV ht hH 𝒜 F T hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hV ht hH 𝒜 F T hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
    (hR : IsReduced c.1.chain.algebra) (hg : OneLabel.HasLevel ρ N g)
    (p : PrimeSpectrum c.1.chain.algebra) :
    ∃ (c' : (actionFibre L e).obj) (f : c ⟶ c'), ((actionFibre L e).p.map f).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((actionFibre L e).p.map f).hom.toRingHom) ∧
      Nonempty ((chartRestriction c').obj ((hoPull (deRhamMap ((chainColour hG e).comp
        (discChain hL hG s)))).obj J) ≅
          (schemeInverse (testHom ((actionFibre L e).p.map f) ≫ loopPointOver hg)).obj K) := by
  let y : (chainsAt e x).obj := ⟨⟨c, m⟩, hm⟩
  let Φ := toOpenGrassmannian hH hL hG τ hx (e := e)
  have hc₀ : IsLoopClass ρ N ((movingClass hV ht).cls (Φ.obj y)) :=
    ⟨_, OneLabel.HasLevel.map hg (crossDisc hG c).chain.map.hom, hc.symm⟩
  have hR' : IsReduced ((openGrassmannian H V).p.obj (Φ.obj y)) := (Φ.w_obj y).symm ▸ hR
  obtain ⟨y', n, ⟨hc', ⟨j⟩⟩, hn, hp⟩ := exists_smooth_of_obj Φ (x := y)
    (R := HasWindowValue hV ht hL J K) (hasWindowValue_of_hom hV ht hL J K)
      (exists_hasWindowValue hV ht hL J K hH 𝒜 F T hρ i hR' hc₀) p
  refine ⟨y'.obj.1, n.hom.1, hn, hp, ?_⟩
  let G := (chainColour hG e).comp (discChain hL hG s)
  obtain ⟨q⟩ := nonempty_chartRestriction_comp_iso G y'.obj.1
  have he : (algSpec (CommRingCat.of k)).map (eqToHom (G.w_obj y'.obj.1)).op ≫ classWindow hc' =
      testHom ((actionFibre L e).p.map n.hom.1) ≫ loopPointOver hg := by
    have h₀ : IsLoopClass ρ N (loopTorsorClass k H c.1.chain.algebra g) := ⟨g, hg, rfl⟩
    refine (map_classWindow hc' _).trans (Eq.trans ((classWindow_eq_iff _ _).2 ?_)
      ((map_classWindow h₀ _).symm.trans
        (congrArg (_ ≫ ·) (classWindow_eq_loopPointOver h₀ hg rfl))))
    refine (congrArg _ ((movingClass hV ht).map_cls (Φ.map n)).symm).trans ?_
    have h₁ : (movingClass hV ht).cls (Φ.obj y) = (torsorGrassmannian (hopfGroup k H)).map
        (crossDisc hG c).chain.map (loopTorsorClass k H _ g) :=
      hc.trans (map_loopTorsorClass _ g).symm
    have key : ∀ {A B C D : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {l : A ⟶ D}
        (_ : f ≫ g ≫ h = l) (z : (torsorGrassmannian (hopfGroup k H)).obj A),
        (torsorGrassmannian (hopfGroup k H)).map h ((torsorGrassmannian (hopfGroup k H)).map g
          ((torsorGrassmannian (hopfGroup k H)).map f z)) =
            (torsorGrassmannian (hopfGroup k H)).map l z := by
      rintro A B C D f g h _ rfl z
      rw [Functor.map_comp_apply, Functor.map_comp_apply]
    exact (congrArg (fun z => (torsorGrassmannian (hopfGroup k H)).map _
      ((torsorGrassmannian (hopfGroup k H)).map _ z)) h₁).trans
        (key (crossDisc_map_comp_w hL hG n.hom.1) _)
  exact ⟨q.app J ≪≫ (schemeInverse ((algSpec (CommRingCat.of k)).map
    (eqToHom (G.w_obj y'.obj.1)).op)).mapIso j ≪≫ eqToIso ((Functor.congr_obj
      (schemeInverse_comp _ _) K).symm.trans (congrArg (fun q => (schemeInverse q).obj K) he))⟩

/-- The value of the kernel at a chain is zero if the loop avoids the level. -/
theorem isZero_kernelValue
    (h : ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
      zeroCrystals _ (avoiding _ {a | (chartedMovingClass hV ht hH 𝒜 F).level ρ N a}))
    (hg : ∀ {S : CommAlgCat.{u} k} (φ : c.1.chain.algebra ⟶ S), Nontrivial S →
      ¬ OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map φ g)) :
    IsZero ((chartRestriction c).obj ((hoPull (deRhamMap ((chainColour hG e).comp
      (discChain hL hG s)))).obj J)) := by
  let a := (toOpenGrassmannian hH hL hG τ hx (e := e)).obj ⟨⟨c, m⟩, hm⟩
  have hc' : (movingClass hV ht).cls a = loopTorsorClass k H _
      ((loopGroupPresheaf k H).map (crossDisc hG c).chain.map g) := hc
  have ha : a ∈ avoiding (openGrassmannian H V) {a | (movingClass hV ht).level ρ N a} :=
    (mem_avoiding_level_iff (movingClass hV ht) hc').2 fun φ hS hφ =>
      hg ((crossDisc hG c).chain.map ≫ φ) hS
        ((hasLevel_map_comp_iff (crossDisc hG c).chain.map φ g).2 hφ)
  let G := (openGrassmannianι H V).comp (grassmannianChains hL 0)
  obtain ⟨i⟩ := nonempty_chartRestriction_comp_iso G a
  obtain ⟨j⟩ := nonempty_chartRestriction_comp_iso ((chainColour hG e).comp (discChain hL hG s)) c
  let r := schemeInverse ((algSpec (CommRingCat.of k)).map (eqToHom (G.w_obj a)).op)
  have : r.IsEquivalence := Joint.isEquivalence_inverse _
  have h₂ : IsZero ((chartRestriction (openPointChain hL a)).obj J) :=
    IsZero.of_full_of_faithful_of_isZero r _ ((isZero_chartRestriction_of_zeroOver
      (zeroOver_openGrassmannian hV ht hL J hH 𝒜 F h) (a := a)
        fun b f d g => ha d (f ≫ g)).of_iso (i.app J).symm)
  exact (Functor.map_isZero (schemeInverse ((algSpec (CommRingCat.of k)).map
    (eqToHom (((chainColour hG e).comp (discChain hL hG s)).w_obj c)).op)) h₂).of_iso (j.app J)

end Under

variable {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {c : (actionFibre L e).obj} {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]
  {g : LoopGroup k H ((lastSlice (colourAction.{u + 1} 0 e) v).p.obj (slicePoint n))}
  (hM : ((isModifications_lastSlice (colourAction.{u + 1} 0 e) v ha).naturalClass hy σ hV ht
    hx).cls (slicePoint n) = loopTorsorClass k H _ g)

include hM

/-- **The value of the kernel at a chain that changes its last bundle by a loop** is, smooth
locally, that of the crystal on the lattice ambient at the inverse loop. -/
theorem exists_kernel_slicePoint
    (i : (hoPullback (windowChains hV ht hH 𝒜 F T hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hV ht hH 𝒜 F T hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
    (hR : IsReduced c.1.chain.algebra) (hg : OneLabel.HasLevel ρ N g⁻¹)
    (p : PrimeSpectrum c.1.chain.algebra) :
    ∃ (c' : (actionFibre L e).obj) (f : c ⟶ c'), ((actionFibre L e).p.map f).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((actionFibre L e).p.map f).hom.toRingHom) ∧
      Nonempty ((chartRestriction c').obj ((hoPull (deRhamMap ((chainColour hG e).comp
        (discChain hL hG s)))).obj J) ≅
          (schemeInverse (testHom ((actionFibre L e).p.map f) ≫ loopPointOver hg)).obj K) := by
  obtain ⟨τ, hτ⟩ := exists_actionPoint_class hG ha n σ hy hV ht hx hM
  have hx' : ⊤ ≤ (chainPoint (x := x) ha n).left ⁻¹ᵁ V := fun _ _ => hx trivial
  exact exists_kernelValue hL hG hH τ hV ht hx' J K 𝒜 F T hρ
    (actingPoint_id (actingPoint_eq_chainPoint ha n hy)) (hτ _) i hR hg p

/-- **The kernel vanishes** at the chains whose loops avoid the level. -/
theorem isZero_kernel_slicePoint
    (h : ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
      zeroCrystals _ (avoiding _ {a | (chartedMovingClass hV ht hH 𝒜 F).level ρ N a}))
    (hn : slicePoint n ∈ avoiding (lastSlice (colourAction.{u + 1} 0 e) v)
      {y | ((isModifications_lastSlice (colourAction.{u + 1} 0 e) v ha).naturalClass hy σ hV ht
        hx).level ρ N y}) :
    IsZero ((chartRestriction c).obj ((hoPull (deRhamMap ((chainColour hG e).comp
      (discChain hL hG s)))).obj J)) := by
  obtain ⟨τ, hτ⟩ := exists_actionPoint_class hG ha n σ hy hV ht hx hM
  have hx' : ⊤ ≤ (chainPoint (x := x) ha n).left ⁻¹ᵁ V := fun _ _ => hx trivial
  exact isZero_kernelValue hL hG hH τ hV ht hx' J 𝒜 F
    (actingPoint_id (actingPoint_eq_chainPoint ha n hy)) (hτ _) h fun φ hS hφ =>
      (mem_avoiding_level_iff _ hM).1 hn φ hS ((hasLevel_map_inv_iff φ g).1 hφ)

end SatakeTheory.MainEquivalence

end
