import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardJoins

/-!
# Chains over the outer part of a chain with roots

Let `v` be a chain with roots over the output of an operation, and let a chain over the operation
have the chain of `v` as its outer part.  After a smooth extension of the algebra the chain has
roots with outer part `v`: roots exist smooth locally, where the relative determinants are free, and
so do maps of roots over the output, as there is one run.

## Main results

* `MainEquivalence.exists_rooted_of_free`: roots of free relative determinants.
* `MainEquivalence.exists_smooth_roots`: roots, after an extension of the target of a map.
* `MainEquivalence.exists_smooth_image`: maps of the outer parts.
* `MainEquivalence.exists_smooth_rooted`: roots with a given outer part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory hiding hoPullback
open FactorisationOperation hiding identity
open SatakeTheory.Factorisation (IsRootProduct)
open SatakeTheory.OneLabel (chainsOver HoldsSmoothLocally)
open scoped TensorProduct

namespace MainEquivalence

/-- One map between objects with several names. -/
theorem eqToHom_comp_conj_comp {C : Type*} [Category* C] {a b x x' y y' : C} (f : a ⟶ b)
    (e₁ : x = x') (e₂ : x' = a) (e₃ : b = y) (e₄ : y = y') (e₅ : x = a) (e₆ : b = y') :
    (eqToHom e₁ ≫ eqToHom e₂ ≫ f ≫ eqToHom e₃) ≫ eqToHom e₄ = eqToHom e₅ ≫ f ≫ eqToHom e₆ := by
  subst e₁ e₂ e₃ e₄
  simp

/-- Properties that hold smooth locally hold after a smooth extension of the target of a map. -/
theorem exists_smooth_of_holdsSmoothLocally {k : Type u} [CommRing k] {Q : ClassicalPrestack k}
    {R : ObjectProperty Q.obj} (h : HoldsSmoothLocally R) (x : Q.obj) {S : CommAlgCat.{u} k}
    (f : Q.p.obj x ⟶ S) (p : PrimeSpectrum S) :
    ∃ (y : Q.obj) (m : x ⟶ y) (g : S ⟶ Q.p.obj y), R y ∧ Q.p.map m = f ≫ g ∧
      g.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) := by
  obtain ⟨y, m, hm⟩ := Q.exists_lift x f
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ Q.p _ _ _ _ _ m hm
  obtain ⟨z, n, hz, hs, hp⟩ := h y p
  refine ⟨z, m ≫ n, Q.p.map n, hz, ?_, hs, hp⟩
  rw [Q.p.map_comp, @IsHomLift.fac' _ _ _ _ Q.p _ _ _ _ f m hm]
  simp

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ : FactorisationOperation.{u + 1}}

include hH in
/-- **Chains with free relative determinants have roots**: the trivial lines. -/
theorem exists_rooted_of_free (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (h : ∀ D, Nonempty (C.RunDet D ≃ₗ[C.algebra] C.algebra)) :
    ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = C := by
  have := invertible_runDet_chainPoint hH C
  choose c hcb hc using fun {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃) =>
    RunMul.exists_bijective_runCompositeMap hH C h
  have hν : IsRootProduct (M := fun D => C.RunDet D) fun h => c h :=
    ⟨fun h₁₂ h h₂₃ h' _ _ _ => (hc h' _ _ _).1 (RunMul.isRunComposite_assoc hH C h₁₂ h h₂₃ h'
        ((hc h₁₂ _ _ _).2 rfl) ((hc h _ _ _).2 rfl) ((hc h₂₃ _ _ _).2 rfl)),
      fun h h' _ _ => ((hc h' _ _ _).1
        (RunMul.isRunComposite_swap C hH h h' ((hc h _ _ _).2 rfl))).symm⟩
  let e := TensorProduct.lid C.algebra C.algebra
  have hμ : IsRootProduct (ρ := C.operation) (M := fun _ => C.algebra) fun _ => e.toLinearMap :=
    ⟨fun _ _ _ _ x y z => mul_assoc x y z, fun _ _ x y => mul_comm y x⟩
  obtain ⟨s, -, hsb, hs⟩ := exists_runSquares hμ (fun _ => e.bijective) hν (fun h => (hcb h).2)
    (fun D _ => (e.trans (h D).some.symm).toLinearMap) fun D _ =>
      (e.trans (h D).some.symm).surjective
  exact ⟨{ chain := C
           root := fun _ => ModuleCat.of C.algebra C.algebra
           invertible := fun _ => inferInstanceAs (Module.Invertible C.algebra C.algebra)
           square := s
           square_bijective := hsb
           mul := fun _ => e.toLinearMap
           mul_bijective := fun _ => e.bijective
           square_mul := fun h x₁ y₁ x₂ y₂ => (hc h _ _ _).2 (hs h x₁ y₁ x₂ y₂)
           mul_mul := fun h₁₂ h h₂₃ h' => hμ.assoc h₁₂ h h₂₃ h'
           mul_swap := fun h h' => hμ.swap h h' }, rfl⟩

include hH in
/-- **Chains have roots** smooth locally. -/
theorem holdsSmoothLocally_rooted : HoldsSmoothLocally (X := chainsOver k H X ρ) fun b =>
    ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = b.1 := fun b p => by
  obtain ⟨g, hg, h⟩ := OneLabel.exists_free_runDet hH b.1 p
  obtain ⟨y, m, hu, hm⟩ := exists_map_isUnit (X := chainsOver k H X ρ) b p hg
  exact ⟨y, m, exists_rooted_of_free hH y.1 (h y.1 m.1 hu), hm⟩

include hH in
/-- Chains have roots after a smooth extension of the target of a map. -/
theorem exists_smooth_roots {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hC : C.operation = ρ)
    {S : CommAlgCat.{u} k} (f : C.algebra ⟶ S) (p : PrimeSpectrum S) :
    ∃ (w : (localFibre hL ρ).obj) (μ : ChainPoint.Hom C w.1.chain) (g : S ⟶ w.1.chain.algebra),
      μ.operation = eqToHom (hC.trans w.2.symm) ∧ μ.map = f ≫ g ∧ g.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) := by
  obtain ⟨⟨y, hy⟩, m, g, ⟨w, rfl⟩, hg⟩ :=
    exists_smooth_of_holdsSmoothLocally (holdsSmoothLocally_rooted (X := X) hH) ⟨C, hC⟩ f p
  exact ⟨⟨w, hy⟩, m.1, g, fiber_map_fst (chainBase k H X) m, hg⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps of chains over a map of operations are maps of the images. -/
theorem exists_image_hom {σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    {w : (localFibre hL ρ).obj} {v : (localFibre hL σ).obj}
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hC : C.operation = ρ)
    (μ : ChainPoint.Hom C w.1.chain) (hμ : μ.operation = eqToHom (hC.trans w.2.symm))
    (m : ChainPoint.Hom C v.1.chain) (hm : m.operation = eqToHom hC ≫ o ≫ eqToHom v.2.symm)
    (a : w.1.chain.algebra ⟶ v.1.chain.algebra) (ha : μ.map ≫ a = m.map) :
    ∃ t : ChainPoint.Hom ((localTransport hL o).obj w).1.chain v.1.chain,
      t.operation = eqToHom (((localTransport hL o).obj w).2.trans v.2.symm) ∧
      (RootedChainPoint.Hom.chain (toImage hL o w)).map ≫ t.map = a := by
  let c := RootedChainPoint.Hom.chain (toImage hL o w)
  have : IsIso c.map := isIso_map_toImage hL o w
  have hc : c.operation = eqToHom w.2 ≫ o ≫ eqToHom ((localTransport hL o).obj w).2.symm :=
    congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) o w)
  obtain ⟨t, ⟨ht₁, ht₂, -⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (ChainPoint.Hom.comp μ c) m
    (eqToHom (((localTransport hL o).obj w).2.trans v.2.symm)) (inv c.map ≫ a)
    ((congrArg (· ≫ _) (congrArg₂ (· ≫ ·) hμ hc)).trans
      ((eqToHom_comp_conj_comp o _ _ _ _ _ _).trans hm.symm))
    ((Category.assoc _ _ _).trans
      ((congrArg (μ.map ≫ ·) (IsIso.hom_inv_id_assoc c.map a)).trans ha))
  exact ⟨t, ht₁, (congrArg (c.map ≫ ·) ht₂).trans (IsIso.hom_inv_id_assoc c.map a)⟩

include hH in
/-- Maps from the chain of the outer part of a chain with roots come from isomorphisms of roots,
smooth locally. -/
theorem exists_smooth_image (hc : (FactorisationOperation.colour ρ).isHecke = true)
    (w : (localFibre hL ρ).obj) (v : (localFibre hL (outputPart ρ)).obj)
    (t : ChainPoint.Hom ((localTransport hL (toOutputPart ρ)).obj w).1.chain v.1.chain)
    (ht : t.operation = eqToHom (((localTransport hL (toOutputPart ρ)).obj w).2.trans v.2.symm))
    (p : PrimeSpectrum v.1.chain.algebra) :
    ∃ (v' : (localFibre hL (outputPart ρ)).obj) (n : v ⟶ v') (w' : (localFibre hL ρ).obj)
      (_ : w ⟶ w'), Nonempty ((localTransport hL (toOutputPart ρ)).obj w' ≅ v') ∧
        (RootedChainPoint.Hom.chain n.1).map.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (RootedChainPoint.Hom.chain n.1).map.hom.toRingHom) := by
  have ho (z : (localFibre hL (outputPart ρ)).obj) : z.1.chain.operation = outputPart ρ := z.2
  have h₁ (z : (localFibre hL (outputPart ρ)).obj) : Nonempty (RootSet z.1.chain.operation) := by
    rw [ho z]
    exact nonempty_rootSet_of_hom_eq_id _ _ hc
  have h₂ (z : (localFibre hL (outputPart ρ)).obj) :
      Subsingleton (RootSet z.1.chain.operation) := by
    rw [ho z]
    exact subsingleton_rootSet_of_hom_eq_id _ _
  have := h₂ ((localTransport hL (toOutputPart ρ)).obj w)
  obtain ⟨v', n, l, hl, hs, hp⟩ := exists_smooth_rootMap hH (Q := localFibre hL (outputPart ρ))
    Functor.Fiber.fiberInclusion (Iso.refl _) h₁ h₂ v p
    (A := ((localTransport hL (toOutputPart ρ)).obj w).1) t
  let F := localTransport hL (toOutputPart ρ)
  let c := RootedChainPoint.Hom.chain (toImage hL (toOutputPart ρ) w)
  have : IsIso c.map := isIso_map_toImage hL (toOutputPart ρ) w
  obtain ⟨w', μ, e, he⟩ :=
    exists_chain_over hL w (c.map ≫ t.map ≫ (RootedChainPoint.Hom.chain n.1).map)
  let c' := RootedChainPoint.Hom.chain (toImage hL (toOutputPart ρ) w')
  have : IsIso c'.map := isIso_map_toImage hL (toOutputPart ρ) w'
  let a := inv c'.map ≫ eqToHom e
  have hn := fiber_map_fst (RootedChainPoint.toBase k H X) n
  let l' : F.obj w ⟶ v' := ⟨l, IsHomLift.of_fac' _ _ _ (F.obj w).2 v'.2
    ((congrArg ChainPoint.Hom.operation hl).trans ((congrArg₂ (· ≫ ·) ht hn).trans
      ((eqToHom_trans _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (eqToHom_trans _ _)).symm)))⟩
  have h₃ : (localFibre hL (outputPart ρ)).p.map (F.map μ) ≫ a =
      (localFibre hL (outputPart ρ)).p.map l' := by
    refine (cancel_epi c.map).1 ?_
    have h₄ : c.map ≫ (RootedChainPoint.Hom.chain (F.map μ).1).map =
        (RootedChainPoint.Hom.chain μ.1).map ≫ c'.map :=
      congrArg ChainPoint.Hom.map (toImage_naturality hL (toOutputPart ρ) μ)
    have h₅ : (RootedChainPoint.Hom.chain l).map = t.map ≫ (RootedChainPoint.Hom.chain n.1).map :=
      congrArg ChainPoint.Hom.map hl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc c'.map _)).trans
        (he.trans (congrArg (c.map ≫ ·) h₅.symm)))))
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := (localFibre hL (outputPart ρ)).existsUnique_factor (F.map μ) l' a h₃
  have : IsIso ((localFibre hL (outputPart ρ)).p.map χ) := by
    rw [hχ]
    exact inferInstanceAs (IsIso (inv c'.map ≫ eqToHom e))
  have := LanglandsTheory.RootedBack.isIso_of_isIso_map (localFibre hL (outputPart ρ)) χ
  exact ⟨v', n, w', μ, ⟨asIso χ⟩, hs, hp⟩

include hH in
/-- **Chains over the outer part of a chain with roots** have roots, smooth locally. -/
theorem exists_smooth_rooted (hc : (FactorisationOperation.colour ρ).isHecke = true)
    {v : (localFibre hL (outputPart ρ)).obj} {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (hC : C.operation = ρ)
    (m : ChainPoint.Hom C v.1.chain)
    (hm : m.operation = eqToHom hC ≫ toOutputPart ρ ≫ eqToHom v.2.symm)
    (p : PrimeSpectrum v.1.chain.algebra) :
    ∃ (v' : (localFibre hL (outputPart ρ)).obj) (n : v ⟶ v') (w : (localFibre hL ρ).obj)
      (μ : ChainPoint.Hom C w.1.chain), μ.operation = eqToHom (hC.trans w.2.symm) ∧
        Nonempty ((localTransport hL (toOutputPart ρ)).obj w ≅ v') ∧
        (RootedChainPoint.Hom.chain n.1).map.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (RootedChainPoint.Hom.chain n.1).map.hom.toRingHom) := by
  obtain ⟨w, μ, g, hμ, hg, hs, hp⟩ := exists_smooth_roots hL hH hC m.map p
  obtain ⟨v₁, n₁, e₁, he₁⟩ := exists_chain_over hL v g
  have h₁ : eqToHom rfl ≫ g ≫ eqToHom e₁.symm = (RootedChainPoint.Hom.chain n₁.1).map := by
    rw [← he₁, Category.assoc, eqToHom_trans, eqToHom_refl, eqToHom_refl, Category.comp_id,
      Category.id_comp]
  obtain ⟨hs₁, q, hq⟩ := h₁ ▸ smooth_eqToHom_comp rfl e₁.symm hs hp
  have hn := fiber_map_fst (RootedChainPoint.toBase k H X) n₁
  obtain ⟨t, ht, -⟩ := exists_image_hom hL hC μ hμ
    (ChainPoint.Hom.comp m (RootedChainPoint.Hom.chain n₁.1))
    ((congrArg₂ (· ≫ ·) hm hn).trans ((eqToHom_conj_comp _ _ _ _ rfl _ _).trans
      (Category.id_comp _))) (eqToHom e₁.symm) ((congrArg (· ≫ _) hg).trans
        ((Category.assoc _ _ _).trans (congrArg (m.map ≫ ·) ((Category.id_comp _).symm.trans h₁))))
  obtain ⟨v', n, w', μ', hw, hs', q', hq'⟩ := exists_smooth_image hL hH hc w v₁ t ht q
  exact ⟨v', n₁ ≫ n, w', ChainPoint.Hom.comp μ (RootedChainPoint.Hom.chain μ'.1),
    (congrArg₂ (· ≫ ·) hμ (fiber_map_fst (RootedChainPoint.toBase k H X) μ')).trans
      (eqToHom_trans _ _), hw, hs₁.comp hs', q', (congrArg (PrimeSpectrum.comap _) hq').trans hq⟩

end MainEquivalence

end
