import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadRooted
import Canon.Lemmas.SatakeTheory.Existence.Signs.RootMaps

/-!
# Maps of chains with one root from maps of chains read

Let chains over an operation with one run be read over another one, and let the chains read have
maps to images of the chains.  Then maps of chains with a root are maps of chains with a map of
these images.

## Main results

* `SatakeTheory.existsUnique_hom_of_read`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory

/-- Maps over an operation are determined by their composites with a map of objects over an
isomorphism of algebras. -/
theorem fiberHom_ext_of_comp {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
    {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {σ : B} {a : C} {b c : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ} (m : a ⟶ b.1)
    [IsIso (p.map m).2] {g g' : b ⟶ c} (h : m ≫ g.1 = m ≫ g'.1) : g = g' := by
  refine Functor.Fiber.hom_ext ((hfac m (m ≫ g.1) (p.map g.1) (p.map_comp _ _).symm).unique
    ⟨rfl, rfl⟩ ⟨Prod.ext ((fiber_map_fst p g').trans (fiber_map_fst p g).symm) ?_, h.symm⟩)
  refine (cancel_epi (p.map m).2).1 ?_
  exact congrArg Prod.snd ((p.map_comp m g'.1).symm.trans ((congrArg p.map h.symm).trans
    (p.map_comp m g.1)))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}
  {ρ σ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ}

/-- Chains over an operation with one run have one run. -/
theorem exists_unique_run [IsProper X.hom] {ρ : FactorisationOperation.{u + 1}}
    (hρ : ∃ E : RootSet ρ, ∀ E', E' = E) (a : RootedFibre k H X ρ) :
    ∃ E : RootSet a.1.chain.operation, ∀ E', E' = E := by
  obtain ⟨a, rfl⟩ := a
  exact hρ

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g}

include hH in
/-- **Maps of chains with one root are maps of chains with a map of images**, for chains read over
another operation. -/
theorem existsUnique_hom_of_read (hρ : ∃ E : RootSet ρ, ∀ E', E' = E)
    (hσ : ∃ E : RootSet σ, ∀ E', E' = E) (hf : r.Follows (.self σ) f o) {a b : RootedFibre k H X ρ}
    (n : forgetObj a ⟶ forgetObj b) {v w : RootedChainPoint.{u, u + 1} k H X}
    {i : v.chain ⟶ readChain a.1.chain (r.cast a.2.symm)}
    {j : w.chain ⟶ readChain b.1.chain (r.cast b.2.symm)}
    {φ : v ⟶ (transportObj (RootedChainPoint.toBase k H X) hR o a).1}
    {ψ : w ⟶ (transportObj (RootedChainPoint.toBase k H X) hR o b).1}
    (hφ : (RootedChainPoint.toChain k H X).map φ = i ≫ readImage hf a)
    (hψ : (RootedChainPoint.toChain k H X).map ψ = j ≫ readImage hf b) (χ : v ⟶ w)
    (hχ : (RootedChainPoint.toChain k H X).map χ ≫ j = i ≫ readMap n.1 (follows_fibre r n)) :
    ∃! u : a ⟶ b, forgetMap u = n ∧
      φ ≫ ((operationTransport (RootedChainPoint.toBase k H X) hR hR' o).map u).1 = χ ≫ ψ := by
  have hq := factorsUniquely_toChain.{u, u + 1} (X := X) hH
  let U := RootedChainPoint.toChain k H X
  let T := operationTransport (RootedChainPoint.toBase k H X) hR hR' o
  let s (a : RootedFibre k H X ρ) := transportHom (RootedChainPoint.toBase k H X) hR o a
  have hs {a b : RootedFibre k H X ρ} (u : a ⟶ b) : s a ≫ (T.map u).1 = u.1 ≫ s b :=
    (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR hR' o u).choose_spec.1.2
  -- the map of the images of the chains
  let x : forgetObj (transportObj (RootedChainPoint.toBase k H X) hR o a) ⟶
      forgetObj (transportObj (RootedChainPoint.toBase k H X) hR o b) :=
    (forgetTransportIso hR chainBase_exists_lift chainBase_existsUnique_factor o a).hom ≫
      imageHom hR chainBase_exists_lift chainBase_existsUnique_factor o n
  have hx : U.map (s a) ≫ x.1 = n.1 ≫ U.map (s b) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (transportHom_comp_forgetTransportIso hR _ _ o a)).trans ?_)
    exact transportHom_comp_imageHom hR _ _ o n
  have hφx : U.map φ ≫ x.1 = U.map (χ ≫ ψ) :=
    (congrArg (· ≫ x.1) hφ).trans ((Category.assoc _ _ _).trans
      ((congrArg (i ≫ ·) (readImage_comp hf n x hx)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ readImage hf b) hχ.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (U.map χ ≫ ·) hψ.symm).trans (U.map_comp χ ψ).symm))))))
  -- with roots
  obtain ⟨l, ⟨hl, hl'⟩, hlu⟩ := hq φ (χ ≫ ψ) x.1 hφx
  obtain ⟨D, hD⟩ := exists_unique_run hρ b
  obtain ⟨E, hE⟩ := exists_unique_run hσ (T.obj b)
  obtain ⟨u, ⟨hu, hu'⟩, huu⟩ := existsUnique_hom_of_image (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h) n.1 hD (s b) hE
    (hD (RootSet.comap _ E) ▸ RootSet.isComap_comap _ E) (s a ≫ l)
    (hx.symm.trans ((congrArg (U.map (s a) ≫ ·) hl.symm).trans (U.map_comp (s a) l).symm))
  have hl₁ : (RootedChainPoint.Hom.chain l).operation = _ :=
    (congrArg ChainPoint.Hom.operation hl).trans (chainFibre_hom_operation x)
  have hu₁ : (RootedChainPoint.Hom.chain u).operation = _ :=
    (congrArg ChainPoint.Hom.operation hu).trans (chainFibre_hom_operation n)
  let u₁ : a ⟶ b := rootedFibreHom u hu₁
  let l₁ : T.obj a ⟶ T.obj b := rootedFibreHom l hl₁
  have : IsIso ((RootedChainPoint.toBase k H X).map (s a)).2 := isIso_map_rootedTransportHom hR o a
  have hT : T.map u₁ = l₁ := fiberHom_ext_of_comp hR' (s a) ((hs u₁).trans hu')
  refine ⟨u₁, ⟨Subtype.ext hu, (congrArg (fun m : T.obj a ⟶ T.obj b => φ ≫ m.1) hT).trans hl'⟩,
    fun v₁ h => Subtype.ext (huu v₁.1 ⟨congrArg Subtype.val h.1, (hs v₁).symm.trans ?_⟩)⟩
  let m : a.1.chain ⟶ (forgetObj (T.obj a)).1 := rootedTransportChain hR o a
  have : IsIso ((chainBase k H X).map m).2 := isIso_map_rootedTransportHom hR o a
  have hx₁ : forgetMap (T.map v₁) = x := fiberHom_ext_of_comp chainBase_existsUnique_factor m
    ((congrArg U.map (hs v₁)).trans ((congrArg (fun n : forgetObj a ⟶ forgetObj b =>
      n.1 ≫ U.map (s b)) h.1).trans hx.symm))
  exact congrArg (s a ≫ ·) (hlu _ ⟨congrArg Subtype.val hx₁, h.2⟩)

include hH in
/-- **Maps to a chain of two steps with roots** are maps of chains with maps to its images over the
union of the steps and over one of them. -/
theorem existsUnique_hom_of_isMapOver {τ σ' : FactorisationOperation.{u + 1}} {g : τ ⟶ σ}
    {g' : τ ⟶ σ'} (hs : IsStepSpan g g') {A B V V' : RootedChainPoint.{u, u + 1} k H X}
    (n : A.chain ⟶ B.chain) {φ : B ⟶ V} {ψ : B ⟶ V'}
    (hφ : IsMapOver (chainBase k H X) g ((RootedChainPoint.toChain k H X).map φ))
    (hψ : IsMapOver (chainBase k H X) g' ((RootedChainPoint.toChain k H X).map ψ)) {l : A ⟶ V}
    {l' : A ⟶ V'} (hl : (RootedChainPoint.toChain k H X).map l =
      n ≫ (RootedChainPoint.toChain k H X).map φ)
    (hl' : (RootedChainPoint.toChain k H X).map l' =
      n ≫ (RootedChainPoint.toChain k H X).map ψ) :
    ∃! χ : A ⟶ B, (RootedChainPoint.toChain k H X).map χ = n ∧ χ ≫ φ = l ∧ χ ≫ ψ = l' := by
  let φ' : B.chain ⟶ V.chain := RootedChainPoint.Hom.chain φ
  let ψ' : B.chain ⟶ V'.chain := RootedChainPoint.Hom.chain ψ
  have : IsIso (ChainPoint.Hom.map φ') := isIso_map_of_isMapOver hφ
  have : IsIso (ChainPoint.Hom.map ψ') := isIso_map_of_isMapOver hψ
  have key := existsUnique_hom_of_isStepSpan (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') rfl rfl n (f := φ') (g := ψ')
    (hs.of_isMapOver hφ hψ)
    (Category.id_comp _).symm (Category.id_comp _).symm (hl.trans (Category.id_comp _).symm)
    (hl'.trans (Category.id_comp _).symm)
  have e : eqToHom rfl ≫ n ≫ eqToHom rfl = n := (Category.id_comp _).trans (Category.comp_id n)
  exact e ▸ key

end SatakeTheory

end
