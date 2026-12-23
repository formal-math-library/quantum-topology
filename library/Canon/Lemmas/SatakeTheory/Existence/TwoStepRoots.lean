import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.StepRoots
import Canon.Lemmas.SatakeTheory.Existence.FactorSquares

/-!
# The roots of two steps from those of one step and of the union

A chain whose runs are two steps and their union has the roots that its images along two morphisms
of chains have: one that joins the steps and one that keeps a single step.  So a functor to chains
of two steps, with these two images lifted to chains with roots, is lifted as well.

## Main results

* `SatakeTheory.exists_rooted_of_images`: the chain with roots;
* `SatakeTheory.existsUnique_hom_of_images`: morphisms to it, with
  `SatakeTheory.existsUnique_hom_of_image` for one step;
* `SatakeTheory.exists_functor_of_images`: the lifted functor.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.Hecke
open scoped TensorProduct

namespace SatakeTheory

section Lifts

variable {𝒢 𝒞 𝒟 : Type*} [Category 𝒢] [Category 𝒞] [Category 𝒟] (T : 𝒞 ⥤ 𝒟)

/-- A functor lifts when its objects do over two images of it, and its morphisms uniquely. -/
theorem exists_functor_of_lifts {I : 𝒢 ⥤ 𝒟} {V V' : 𝒢 ⥤ 𝒞} (f : I ⟶ V ⋙ T) (g : I ⟶ V' ⋙ T)
    (hobj : ∀ a, ∃ (w : 𝒞) (e : T.obj w = I.obj a) (φ : w ⟶ V.obj a) (ψ : w ⟶ V'.obj a),
      T.map φ = eqToHom e ≫ f.app a ∧ T.map ψ = eqToHom e ≫ g.app a)
    (hmap : ∀ {A B : 𝒞} {a b : 𝒢} (hA : T.obj A = I.obj a) (hB : T.obj B = I.obj b)
      (n : I.obj a ⟶ I.obj b) {φ : B ⟶ V.obj b} {ψ : B ⟶ V'.obj b}
      (_ : T.map φ = eqToHom hB ≫ f.app b) (_ : T.map ψ = eqToHom hB ≫ g.app b)
      {l : A ⟶ V.obj b} {l' : A ⟶ V'.obj b} (_ : T.map l = eqToHom hA ≫ n ≫ f.app b)
      (_ : T.map l' = eqToHom hA ≫ n ≫ g.app b),
      ∃! χ : A ⟶ B, T.map χ = eqToHom hA ≫ n ≫ eqToHom hB.symm ∧ χ ≫ φ = l ∧ χ ≫ ψ = l') :
    ∃ (J : 𝒢 ⥤ 𝒞) (e : J ⋙ T = I) (φ : J ⟶ V) (ψ : J ⟶ V'),
      Functor.whiskerRight φ T = eqToHom e ≫ f ∧ Functor.whiskerRight ψ T = eqToHom e ≫ g := by
  choose w e φ ψ hφ hψ using hobj
  choose map hmap humap using fun {a b} (m : a ⟶ b) => hmap (e a) (e b) (I.map m) (hφ b) (hψ b)
    (l := φ a ≫ V.map m) (l' := ψ a ≫ V'.map m)
    (by rw [T.map_comp, hφ, Category.assoc, f.naturality]; rfl)
    (by rw [T.map_comp, hψ, Category.assoc, g.naturality]; rfl)
  let J : 𝒢 ⥤ 𝒞 :=
    { obj := w
      map := map
      map_id := fun a => (humap (𝟙 a) (𝟙 (w a)) ⟨by simp, by simp, by simp⟩).symm
      map_comp := fun {a b c} m m' => (humap (m ≫ m') (map m ≫ map m') ⟨by
          rw [T.map_comp, (hmap m).1, (hmap m').1]
          simp, by
          rw [Category.assoc, (hmap m').2.1, ← Category.assoc, (hmap m).2.1]
          simp, by
          rw [Category.assoc, (hmap m').2.2, ← Category.assoc, (hmap m).2.2]
          simp⟩).symm }
  refine ⟨J, CategoryTheory.Functor.ext e fun a b m => (hmap m).1,
    ⟨φ, fun a b m => (hmap m).2.1⟩, ⟨ψ, fun a b m => (hmap m).2.2⟩, ?_, ?_⟩
  · ext a
    simp [hφ]
  · ext a
    simp [hψ]

end Lifts

/-- The runs of an operation are two steps and their union. -/
structure IsStepPair {ρ : FactorisationOperation.{w}} (D₁ D₂ D₃ : RootSet ρ) : Prop where
  isSplit : RootSet.IsSplit D₁ D₂ D₃
  eq_or_eq_or_eq : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃
  eq_of_isSplit : ∀ {A B D}, RootSet.IsSplit A B D → A = D₁ ∧ B = D₂ ∧ D = D₃

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)

include hinv in
/-- A map of roots to a chain with one run that squares to images gives a morphism. -/
theorem exists_hom_of_one_run {A B : RootedChainPoint.{u, w} k H X} (f : A.chain ⟶ B.chain)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation} (hE : ∀ E', E' = E)
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E)
    (r : A.root D →ₛₗ[(ChainPoint.Hom.map f).hom.toRingHom] B.root E)
    (hr : ∀ x y, B.square E (r x ⊗ₜ r y) = runPush hpush f h (A.square D (x ⊗ₜ y))) :
    ∃ m : A ⟶ B, RootedChainPoint.Hom.chain m = f ∧
      ∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation D E) (x),
        m.root e x = r x := by
  obtain rfl := h.eq_comap
  obtain ⟨s, hs, rfl⟩ : ∃ s : ∀ E', A.root (RootSet.comap (ChainPoint.Hom.operation f) E') →ₛₗ[
      (ChainPoint.Hom.map f).hom.toRingHom] B.root E', (∀ E' x y, B.square E' (s E' x ⊗ₜ s E' y) =
        runPush hpush f (RootSet.isComap_comap _ E') (A.square _ (x ⊗ₜ y))) ∧ s E = r :=
    ⟨fun E' => (hE E').symm ▸ r, fun E' => by obtain rfl := hE E'; exact hr, rfl⟩
  obtain ⟨m, hm, h'⟩ := exists_rootedHom hinv hpush f
    (fun {_ E'} e => semilinearComp (ν := (ChainPoint.Hom.map f).hom.toRingHom) (s E')
      (A.rootCast e.eq_comap) (fun _ => rfl))
    (fun {_ E'} e x y => by
      obtain rfl := e.eq_comap
      exact hs E' x y)
    (fun {_ _ _ E₁ _ E₃} _ _ _ _ e _ _ =>
      absurd ((hE E₁).trans (hE E₃).symm) (ne_of_isSplit e).2.1)
  exact ⟨m, hm, h' h⟩

include hinv in
/-- Along a morphism over an isomorphism of algebras roots pull back. -/
theorem exists_root_of_isIso {c : ChainPoint.{u, w} X (hopfGroup k H)}
    {v : RootedChainPoint.{u, w} k H X} (f : c ⟶ v.chain) [IsIso (ChainPoint.Hom.map f)]
    {D : RootSet c.operation} {E : RootSet v.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E) :
    ∃ (M : ModuleCat.{u} c.algebra) (s : c.SquareMap D M)
      (j : M →ₛₗ[(ChainPoint.Hom.map f).hom.toRingHom] v.root E),
      Module.Invertible c.algebra M ∧ Function.Bijective s ∧
        ∀ x y, v.square E (j x ⊗ₜ j y) = runPush hpush f h (s (x ⊗ₜ y)) := by
  have hσ : ∀ r, (inv (ChainPoint.Hom.map f)).hom.toRingHom
      ((ChainPoint.Hom.map f).hom.toRingHom r) = r := fun r =>
    congrArg (fun e : c.algebra ⟶ c.algebra => e.hom r) (IsIso.hom_inv_id (ChainPoint.Hom.map f))
  have hτ : ∀ r, (ChainPoint.Hom.map f).hom.toRingHom
      ((inv (ChainPoint.Hom.map f)).hom.toRingHom r) = r := fun r =>
    congrArg (fun e : v.chain.algebra ⟶ v.chain.algebra => e.hom r)
      (IsIso.inv_hom_id (ChainPoint.Hom.map f))
  have := v.invertible E
  have := hinv c D
  have := hinv v.chain E
  obtain ⟨M, i, hM, hi⟩ :=
    exists_baseChange_line (inv (ChainPoint.Hom.map f)).hom.toRingHom (v.root E)
  obtain ⟨j, -, hj⟩ := exists_inverse_of_span hτ hσ hi
  obtain ⟨q, hq, hq'⟩ := exists_inverse_of_span hσ hτ (span_runPush hpush f h)
  obtain ⟨s, hs⟩ := exists_tensor_extension hi hi (v.square E) q
  refine ⟨M, s, j, hM, bijective_of_tensor_extension (v.square_bijective E).surjective
    (top_unique fun z _ => Submodule.subset_span ⟨_, hq z⟩) hs, fun x y => ?_⟩
  have e := hs (j x) (j y)
  rw [hj, hj] at e
  exact (hq' _).symm.trans (congrArg (runPush hpush f h) e.symm)

/-- **Roots of two steps and of their union with a product are roots of all runs with products.** -/
theorem exists_runRoots_of_three {c : ChainPoint.{u, w} X (hopfGroup k H)}
    {D₁ D₂ D₃ : RootSet c.operation} (hc : IsStepPair D₁ D₂ D₃) {M₁ M₂ M₃ : ModuleCat.{u} c.algebra}
    (h₁ : Module.Invertible c.algebra M₁) (h₂ : Module.Invertible c.algebra M₂)
    (h₃ : Module.Invertible c.algebra M₃) {s₁ : c.SquareMap D₁ M₁} (hs₁ : Function.Bijective s₁)
    {s₂ : c.SquareMap D₂ M₂} (hs₂ : Function.Bijective s₂) {s₃ : c.SquareMap D₃ M₃}
    (hs₃ : Function.Bijective s₃) (μ : M₁ ⊗[c.algebra] M₂ ≃ₗ[c.algebra] M₃)
    (hμ : c.IsSquareMul hc.isSplit s₁ s₂ s₃ μ) :
    ∃ (Q : RunRoots c) (mul : ∀ {A B D : RootSet c.operation} (_ : RootSet.IsSplit A B D),
        Q.root A ⊗[c.algebra] Q.root B →ₗ[c.algebra] Q.root D),
      (∀ {A B D} (h : RootSet.IsSplit A B D), Function.Bijective (mul h) ∧
        c.IsSquareMul h (Q.square A) (Q.square B) (Q.square D) (mul h)) ∧
      (∃ e : M₁ ≃ₗ[c.algebra] Q.root D₁, ∀ x y, Q.square D₁ (e x ⊗ₜ e y) = s₁ (x ⊗ₜ y)) ∧
      (∃ e : M₂ ≃ₗ[c.algebra] Q.root D₂, ∀ x y, Q.square D₂ (e x ⊗ₜ e y) = s₂ (x ⊗ₜ y)) ∧
      ∃ e : M₃ ≃ₗ[c.algebra] Q.root D₃, ∀ x y, Q.square D₃ (e x ⊗ₜ e y) = s₃ (x ⊗ₜ y) := by
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_family_of_three hc.isSplit hc.eq_or_eq_or_eq
    (F := fun D => Σ' M : ModuleCat.{u} c.algebra,
      {s : c.SquareMap D M // Module.Invertible c.algebra M ∧ Function.Bijective s})
    ⟨M₁, s₁, h₁, hs₁⟩ ⟨M₂, s₂, h₂, hs₂⟩ ⟨M₃, s₃, h₃, hs₃⟩
  let Q : RunRoots c := ⟨fun D => (d D).1, fun D => (d D).2.2.1, fun D => (d D).2.1,
    fun D => (d D).2.2.2⟩
  have key : ∀ {D} {M : ModuleCat.{u} c.algebra}
      {s : {s : c.SquareMap D M // Module.Invertible c.algebra M ∧ Function.Bijective s}},
      d D = ⟨M, s⟩ → ∃ e : M ≃ₗ[c.algebra] Q.root D,
        ∀ x y, Q.square D (e x ⊗ₜ e y) = s.1 (x ⊗ₜ y) := by
    intro D M s h
    change ∃ e : M ≃ₗ[c.algebra] (d D).1, ∀ x y, (d D).2.1.1 (e x ⊗ₜ e y) = _
    rw [h]
    exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  obtain ⟨e₁, he₁⟩ := key hd₁
  obtain ⟨e₂, he₂⟩ := key hd₂
  obtain ⟨e₃, he₃⟩ := key hd₃
  choose mul hm using fun {A B D : RootSet c.operation} (h : RootSet.IsSplit A B D) =>
    show ∃ m : Q.root A ⊗[c.algebra] Q.root B →ₗ[c.algebra] Q.root D, Function.Bijective m ∧
        c.IsSquareMul h (Q.square A) (Q.square B) (Q.square D) m from by
      obtain ⟨rfl, rfl, rfl⟩ := hc.eq_of_isSplit h
      refine ⟨((TensorProduct.congr e₁ e₂).symm ≪≫ₗ μ ≪≫ₗ e₃).toLinearMap,
        LinearEquiv.bijective _, fun x₁ y₁ x₂ y₂ => ?_⟩
      obtain ⟨x₁, rfl⟩ := e₁.surjective x₁
      obtain ⟨y₁, rfl⟩ := e₁.surjective y₁
      obtain ⟨x₂, rfl⟩ := e₂.surjective x₂
      obtain ⟨y₂, rfl⟩ := e₂.surjective y₂
      simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul,
        LinearEquiv.symm_apply_apply, he₁, he₂, he₃]
      exact hμ x₁ y₁ x₂ y₂
  exact ⟨Q, mul, hm, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩⟩

include hinv hmul in
/-- A root of one step and one of the union have a quotient at the other step. -/
theorem exists_runRoots_of_step {c : ChainPoint.{u, w} X (hopfGroup k H)}
    {D₁ D₂ D₃ S : RootSet c.operation} (hc : IsStepPair D₁ D₂ D₃) (hS : S = D₁ ∨ S = D₂)
    {M N : ModuleCat.{u} c.algebra} (hM : Module.Invertible c.algebra M)
    (hN : Module.Invertible c.algebra N) {s : c.SquareMap S M} (hs : Function.Bijective s)
    {t : c.SquareMap D₃ N} (ht : Function.Bijective t) :
    ∃ (Q : RunRoots c) (mul : ∀ {A B D : RootSet c.operation} (_ : RootSet.IsSplit A B D),
        Q.root A ⊗[c.algebra] Q.root B →ₗ[c.algebra] Q.root D),
      (∀ {A B D} (h : RootSet.IsSplit A B D), Function.Bijective (mul h) ∧
        c.IsSquareMul h (Q.square A) (Q.square B) (Q.square D) (mul h)) ∧
      (∃ e : M ≃ₗ[c.algebra] Q.root S, ∀ x y, Q.square S (e x ⊗ₜ e y) = s (x ⊗ₜ y)) ∧
      ∃ e : N ≃ₗ[c.algebra] Q.root D₃, ∀ x y, Q.square D₃ (e x ⊗ₜ e y) = t (x ⊗ₜ y) := by
  obtain ⟨m, hm, hm'⟩ := hmul c hc.isSplit
  have := hinv c S
  rcases hS with rfl | rfl
  · obtain ⟨M₂, s₂, μ, h₂, hs₂, hμ⟩ := exists_second_square hm M N hs ht
    obtain ⟨Q, mul, hQ, h₁, -, h₃⟩ := exists_runRoots_of_three hc hM h₂ hN hs hs₂ ht μ
      fun x₁ y₁ x₂ y₂ => (hm' _ _ _).2 (hμ x₁ y₁ x₂ y₂)
    exact ⟨Q, mul, hQ, h₁, h₃⟩
  · obtain ⟨M₁, s₁, μ, h₁, hs₁, hμ⟩ := exists_first_square hm M N hs ht
    obtain ⟨Q, mul, hQ, -, h₂, h₃⟩ := exists_runRoots_of_three hc h₁ hM hN hs₁ hs ht μ
      fun x₁ y₁ x₂ y₂ => (hm' _ _ _).2 (hμ x₁ y₁ x₂ y₂)
    exact ⟨Q, mul, hQ, h₂, h₃⟩

/-- Maps of roots that square to images do so from isomorphic roots. -/
theorem exists_rootMap_of_equiv {c : ChainPoint.{u, w} X (hopfGroup k H)}
    {v : RootedChainPoint.{u, w} k H X} {f : c ⟶ v.chain} {D : RootSet c.operation}
    {E : RootSet v.chain.operation} {h : RootSet.IsComap (ChainPoint.Hom.operation f) D E}
    {M N : ModuleCat.{u} c.algebra} {s : c.SquareMap D M} {t : c.SquareMap D N}
    {j : M →ₛₗ[(ChainPoint.Hom.map f).hom.toRingHom] v.root E}
    (hj : ∀ x y, v.square E (j x ⊗ₜ j y) = runPush hpush f h (s (x ⊗ₜ y)))
    (e : M ≃ₗ[c.algebra] N) (he : ∀ x y, t (e x ⊗ₜ e y) = s (x ⊗ₜ y)) :
    ∃ r : N →ₛₗ[(ChainPoint.Hom.map f).hom.toRingHom] v.root E,
      ∀ x y, v.square E (r x ⊗ₜ r y) = runPush hpush f h (t (x ⊗ₜ y)) := by
  refine ⟨semilinearComp j e.symm.toLinearMap (fun _ => rfl), fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [he, ← hj]
  simp only [semilinearComp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

include hinv hpush hmul in
/-- **A chain of two steps has roots over those of two images**, one that joins the steps and one
that keeps one of them. -/
theorem exists_rooted_of_images {c : ChainPoint.{u, w} X (hopfGroup k H)}
    {D₁ D₂ D₃ S : RootSet c.operation} (hc : IsStepPair D₁ D₂ D₃) (hS : S = D₁ ∨ S = D₂)
    {v v' : RootedChainPoint.{u, w} k H X} (f : c ⟶ v.chain) (g : c ⟶ v'.chain)
    [IsIso (ChainPoint.Hom.map f)] [IsIso (ChainPoint.Hom.map g)] {E : RootSet v.chain.operation}
    {F : RootSet v'.chain.operation} (hE : ∀ E', E' = E) (hF : ∀ F', F' = F)
    (hf : RootSet.IsComap (ChainPoint.Hom.operation f) D₃ E)
    (hg : RootSet.IsComap (ChainPoint.Hom.operation g) S F) :
    ∃ (w : RootedChainPoint.{u, w} k H X) (e : w.chain = c) (φ : w ⟶ v) (ψ : w ⟶ v'),
      (RootedChainPoint.toChain k H X).map φ = eqToHom e ≫ f ∧
        (RootedChainPoint.toChain k H X).map ψ = eqToHom e ≫ g := by
  obtain ⟨N, t, j, hN, ht, hj⟩ := exists_root_of_isIso hinv hpush f hf
  obtain ⟨M, s, i, hM, hs, hi⟩ := exists_root_of_isIso hinv hpush g hg
  obtain ⟨Q, mul, hQ, ⟨e, he⟩, e₃, he₃⟩ := exists_runRoots_of_step hinv hmul hc hS hM hN hs ht
  obtain ⟨r, hr⟩ := exists_rootMap_of_equiv hpush hj e₃ he₃
  obtain ⟨r', hr'⟩ := exists_rootMap_of_equiv hpush hi e he
  let w : RootedChainPoint.{u, w} k H X :=
    { chain := c
      root := Q.root
      invertible := Q.invertible
      square := Q.square
      square_bijective := Q.square_bijective
      mul := mul
      mul_bijective := fun h => (hQ h).1
      square_mul := fun h => (hQ h).2
      mul_mul := fun h₁₂ h _ _ => absurd ((hc.eq_of_isSplit h).1.symm.trans
        (hc.eq_of_isSplit h₁₂).2.2) (ne_of_isSplit hc.isSplit).2.1
      mul_swap := fun h h' => absurd ((hc.eq_of_isSplit h).1.symm.trans
        (hc.eq_of_isSplit h').2.1) (ne_of_isSplit hc.isSplit).1 }
  obtain ⟨φ, hφ, -⟩ := exists_hom_of_one_run hinv hpush (A := w) f hE hf r hr
  obtain ⟨ψ, hψ, -⟩ := exists_hom_of_one_run hinv hpush (A := w) g hF hg r' hr'
  exact ⟨w, rfl, φ, ψ, hφ.trans (Category.id_comp f).symm, hψ.trans (Category.id_comp g).symm⟩

section Morphisms

variable {A B C : RootedChainPoint.{u, w} k H X} (n : A.chain ⟶ B.chain)

include hinv hpush in
/-- A morphism to an image over an isomorphism of algebras gives a map of the root. -/
theorem exists_root_of_image (φ : B ⟶ C) [IsIso (RootedChainPoint.Hom.chain φ).map] (l : A ⟶ C)
    (hl : ChainPoint.Hom.comp n (RootedChainPoint.Hom.chain φ) = RootedChainPoint.Hom.chain l)
    {D : RootSet B.chain.operation} {E : RootSet C.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D E)
    (h' : RootSet.IsComap (RootedChainPoint.Hom.chain l).operation
      (RootSet.comap (ChainPoint.Hom.operation n) D) E) :
    ∃ r : A.root (RootSet.comap (ChainPoint.Hom.operation n) D) →ₛₗ[
        (ChainPoint.Hom.map n).hom.toRingHom] B.root D,
      (∀ x, φ.root h (r x) = l.root h' x) ∧ ∀ x y, B.square D (r x ⊗ₜ r y) =
        runPush hpush n (RootSet.isComap_comap _ D) (A.square _ (x ⊗ₜ y)) := by
  have := B.invertible D
  have := C.invertible E
  obtain ⟨g, -, hg⟩ := exists_inverse_of_span
    (τ := (inv (RootedChainPoint.Hom.chain φ).map).hom.toRingHom)
    (fun r => congrArg (fun e : B.chain.algebra ⟶ B.chain.algebra => e.hom r)
      (IsIso.hom_inv_id (RootedChainPoint.Hom.chain φ).map))
    (fun s => congrArg (fun e : C.chain.algebra ⟶ C.chain.algebra => e.hom s)
      (IsIso.inv_hom_id (RootedChainPoint.Hom.chain φ).map))
    (RootedChainPoint.Hom.span_root φ h)
  have hmap : ChainPoint.Hom.map n = (RootedChainPoint.Hom.chain l).map ≫
      inv (RootedChainPoint.Hom.chain φ).map :=
    (IsIso.eq_comp_inv _).2 (congrArg ChainPoint.Hom.map hl)
  refine ⟨semilinearComp g (l.root h') fun x =>
    congrArg (fun e : A.chain.algebra ⟶ B.chain.algebra => e.hom x) hmap, fun x => hg _,
      fun x y => ?_⟩
  apply injective_runPush hinv hpush (f := RootedChainPoint.Hom.chain φ) (h := h) inferInstance
  rw [runPush_comp hpush (RootedChainPoint.Hom.chain φ) h hl h', ← square_root hpush φ h,
    ← square_root hpush l h']
  exact congrArg₂ (fun a b => C.square E (a ⊗ₜ b)) (hg _) (hg _)

include hinv in
/-- Maps of the roots of two steps and of their union that keep the product form a morphism. -/
theorem exists_hom_of_three {D₁ D₂ D₃ : RootSet B.chain.operation} (hB : IsStepPair D₁ D₂ D₃)
    {r₁ : A.root (RootSet.comap (ChainPoint.Hom.operation n) D₁) →ₛₗ[
      (ChainPoint.Hom.map n).hom.toRingHom] B.root D₁}
    {r₂ : A.root (RootSet.comap (ChainPoint.Hom.operation n) D₂) →ₛₗ[
      (ChainPoint.Hom.map n).hom.toRingHom] B.root D₂}
    {r₃ : A.root (RootSet.comap (ChainPoint.Hom.operation n) D₃) →ₛₗ[
      (ChainPoint.Hom.map n).hom.toRingHom] B.root D₃}
    (hr₁ : ∀ x y, B.square D₁ (r₁ x ⊗ₜ r₁ y) =
      runPush hpush n (RootSet.isComap_comap _ D₁) (A.square _ (x ⊗ₜ y)))
    (hr₂ : ∀ x y, B.square D₂ (r₂ x ⊗ₜ r₂ y) =
      runPush hpush n (RootSet.isComap_comap _ D₂) (A.square _ (x ⊗ₜ y)))
    (hr₃ : ∀ x y, B.square D₃ (r₃ x ⊗ₜ r₃ y) =
      runPush hpush n (RootSet.isComap_comap _ D₃) (A.square _ (x ⊗ₜ y)))
    (h : ∀ x y, r₃ (A.mul (hB.isSplit.comap (RootSet.isComap_comap _ D₁)
      (RootSet.isComap_comap _ D₂) (RootSet.isComap_comap _ D₃)) (x ⊗ₜ y)) =
        B.mul hB.isSplit (r₁ x ⊗ₜ r₂ y)) :
    ∃ χ : A ⟶ B, RootedChainPoint.Hom.chain χ = n ∧
      (∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation n) D₁) D₁) (x), χ.root e x = r₁ x) ∧
      (∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation n) D₂) D₂) (x), χ.root e x = r₂ x) ∧
      ∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation n) D₃) D₃) (x), χ.root e x = r₃ x := by
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_family_of_three hB.isSplit hB.eq_or_eq_or_eq
    (F := fun E => A.root (RootSet.comap (ChainPoint.Hom.operation n) E) →ₛₗ[
      (ChainPoint.Hom.map n).hom.toRingHom] B.root E) r₁ r₂ r₃
  obtain ⟨χ, hχ, hr⟩ := exists_rootedHom hinv hpush n
    (fun {_ E} e => semilinearComp (ν := (ChainPoint.Hom.map n).hom.toRingHom) (s E)
      (A.rootCast e.eq_comap) (fun _ => rfl))
    (fun {_ E} e x y => by
      obtain rfl := e.eq_comap
      change B.square E (s E x ⊗ₜ s E y) = _
      rcases hB.eq_or_eq_or_eq E with rfl | rfl | rfl
      · rw [hs₁]
        exact hr₁ x y
      · rw [hs₂]
        exact hr₂ x y
      · rw [hs₃]
        exact hr₃ x y)
    (fun {_ _ _ F₁ F₂ F₃} e₁ e₂ e₃ d e x y => by
      obtain rfl := e₁.eq_comap
      obtain rfl := e₂.eq_comap
      obtain rfl := e₃.eq_comap
      obtain ⟨rfl, rfl, rfl⟩ := hB.eq_of_isSplit e
      change s F₃ _ = B.mul e (s F₁ x ⊗ₜ s F₂ y)
      rw [hs₁, hs₂, hs₃]
      exact h x y)
  exact ⟨χ, hχ, fun e x => (hr (RootSet.isComap_comap _ D₁) e x).trans (LinearMap.congr_fun hs₁ x),
    fun e x => (hr (RootSet.isComap_comap _ D₂) e x).trans (LinearMap.congr_fun hs₂ x),
    fun e x => (hr (RootSet.isComap_comap _ D₃) e x).trans (LinearMap.congr_fun hs₃ x)⟩

include hinv hpush hmul hcomp in
/-- **Maps of the roots of one step and of the union come from one morphism.** -/
theorem existsUnique_hom_of_step {D₁ D₂ D₃ S : RootSet B.chain.operation}
    (hB : IsStepPair D₁ D₂ D₃) (hS : S = D₁ ∨ S = D₂)
    {r : A.root (RootSet.comap (ChainPoint.Hom.operation n) S) →ₛₗ[
      (ChainPoint.Hom.map n).hom.toRingHom] B.root S}
    {t : A.root (RootSet.comap (ChainPoint.Hom.operation n) D₃) →ₛₗ[
      (ChainPoint.Hom.map n).hom.toRingHom] B.root D₃}
    (hr : ∀ x y, B.square S (r x ⊗ₜ r y) =
      runPush hpush n (RootSet.isComap_comap _ S) (A.square _ (x ⊗ₜ y)))
    (ht : ∀ x y, B.square D₃ (t x ⊗ₜ t y) =
      runPush hpush n (RootSet.isComap_comap _ D₃) (A.square _ (x ⊗ₜ y))) :
    ∃! χ : A ⟶ B, RootedChainPoint.Hom.chain χ = n ∧
      (∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation n) S) S) (x), χ.root e x = r x) ∧
      ∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation n) D₃) D₃) (x), χ.root e x = t x := by
  have := fun D => A.invertible D
  have := fun D => B.invertible D
  have := hinv B.chain
  have hA := hB.isSplit.comap (RootSet.isComap_comap (ChainPoint.Hom.operation n) D₁)
    (RootSet.isComap_comap _ D₂) (RootSet.isComap_comap _ D₃)
  obtain ⟨m, -, hm⟩ := hmul A.chain hA
  obtain ⟨m', hm', hm''⟩ := hmul B.chain hB.isSplit
  have hp : ∀ x y, runPush hpush n (RootSet.isComap_comap _ D₃) (m (x ⊗ₜ y)) =
      m' (runPush hpush n (RootSet.isComap_comap _ D₁) x ⊗ₜ
        runPush hpush n (RootSet.isComap_comap _ D₂) y) := fun x y =>
    (hm'' _ _ _).1 (hcomp n (RootSet.isComap_comap _ D₁) (RootSet.isComap_comap _ D₂)
      (RootSet.isComap_comap _ D₃) hA hB.isSplit ((isRunPushed_iff hpush n _).2 rfl)
      ((isRunPushed_iff hpush n _).2 rfl) ((isRunPushed_iff hpush n _).2 rfl)
      ((hm _ _ _).2 rfl))
  have hμ := fun x₁ y₁ x₂ y₂ => (hm _ _ _).1 (A.square_mul hA x₁ y₁ x₂ y₂)
  have hν := fun x₁ y₁ x₂ y₂ => (hm'' _ _ _).1 (B.square_mul hB.isSplit x₁ y₁ x₂ y₂)
  rcases hS with rfl | rfl
  · obtain ⟨r₂, hr₂, h, hu⟩ := exists_second_map (A.square_bijective _).surjective
      (B.square_bijective S).surjective (span_runPush hpush n _) hr ht (B.mul_bijective hB.isSplit)
      hm'.injective hp hμ hν
    obtain ⟨χ, hχ, h₁, h₂, h₃⟩ := exists_hom_of_three hinv hpush n hB hr hr₂ ht h
    refine ⟨χ, ⟨hχ, h₁, h₃⟩, ?_⟩
    rintro χ' ⟨hc, k₁, k₃⟩
    subst hc
    refine RootedChainPoint.Hom.ext' hχ.symm fun {D E} e e' x => ?_
    obtain rfl := e.eq_comap
    rcases hB.eq_or_eq_or_eq E with rfl | rfl | rfl
    · exact (k₁ e x).trans (h₁ e' x).symm
    · refine (LinearMap.congr_fun (hu (χ'.root e) fun a b => ?_) x).trans (h₂ e' x).symm
      rw [← k₃ (RootSet.isComap_comap _ _), ← k₁ (RootSet.isComap_comap _ _)]
      exact RootedChainPoint.Hom.root_mul χ' _ _ _ hA hB.isSplit a b
    · exact (k₃ e x).trans (h₃ e' x).symm
  · obtain ⟨r₁, hr₁, h, hu⟩ := exists_first_map (A.square_bijective _).surjective
      (B.square_bijective S).surjective (span_runPush hpush n _) hr ht (B.mul_bijective hB.isSplit)
      hm'.injective hp hμ hν
    obtain ⟨χ, hχ, h₁, h₂, h₃⟩ := exists_hom_of_three hinv hpush n hB hr₁ hr ht h
    refine ⟨χ, ⟨hχ, h₂, h₃⟩, ?_⟩
    rintro χ' ⟨hc, k₂, k₃⟩
    subst hc
    refine RootedChainPoint.Hom.ext' hχ.symm fun {D E} e e' x => ?_
    obtain rfl := e.eq_comap
    rcases hB.eq_or_eq_or_eq E with rfl | rfl | rfl
    · refine (LinearMap.congr_fun (hu (χ'.root e) fun a b => ?_) x).trans (h₁ e' x).symm
      rw [← k₃ (RootSet.isComap_comap _ _), ← k₂ (RootSet.isComap_comap _ _)]
      exact RootedChainPoint.Hom.root_mul χ' _ _ _ hA hB.isSplit a b
    · exact (k₂ e x).trans (h₂ e' x).symm
    · exact (k₃ e x).trans (h₃ e' x).symm

/-- A morphism to a chain with one run is given by its morphism of chains and the map of the
root. -/
theorem comp_eq_iff_of_one_run {V : RootedChainPoint.{u, w} k H X} {φ : B ⟶ V} {l : A ⟶ V}
    {χ : A ⟶ B} (hl : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain χ)
      (RootedChainPoint.Hom.chain φ) = RootedChainPoint.Hom.chain l)
    {D : RootSet B.chain.operation} {E : RootSet V.chain.operation} (hE : ∀ E', E' = E)
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D E) :
    χ ≫ φ = l ↔ ∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
        (RootSet.comap (RootedChainPoint.Hom.chain χ).operation D) D)
      (e' : RootSet.IsComap (RootedChainPoint.Hom.chain l).operation
        (RootSet.comap (RootedChainPoint.Hom.chain χ).operation D) E) (x),
      φ.root h (χ.root e x) = l.root e' x := by
  constructor
  · rintro rfl e e' x
    exact (RootedChainPoint.Hom.comp_root χ φ e' e h x).symm
  · intro H
    refine RootedChainPoint.Hom.ext' hl fun {D' E'} e e' x => ?_
    obtain rfl := hE E'
    obtain rfl := e.eq_comap.trans ((RootSet.isComap_comap _ D).comp h).eq_comap.symm
    exact (RootedChainPoint.Hom.comp_root χ φ e (RootSet.isComap_comap _ D) h x).trans (H _ e' x)

include hinv hpush in
/-- **Morphisms to a chain with one run** are morphisms of chains with a morphism to an image. -/
theorem existsUnique_hom_of_image {D : RootSet B.chain.operation} (hD : ∀ D', D' = D)
    {V : RootedChainPoint.{u, w} k H X} (φ : B ⟶ V) [IsIso (RootedChainPoint.Hom.chain φ).map]
    {E : RootSet V.chain.operation} (hE : ∀ E', E' = E)
    (hφ : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D E) (l : A ⟶ V)
    (hl : ChainPoint.Hom.comp n (RootedChainPoint.Hom.chain φ) = RootedChainPoint.Hom.chain l) :
    ∃! χ : A ⟶ B, RootedChainPoint.Hom.chain χ = n ∧ χ ≫ φ = l := by
  have e : RootSet.IsComap (RootedChainPoint.Hom.chain l).operation
      (RootSet.comap (ChainPoint.Hom.operation n) D) E := hl ▸ (RootSet.isComap_comap _ D).comp hφ
  obtain ⟨t, ht, ht'⟩ := exists_root_of_image hinv hpush n φ l hl hφ e
  obtain ⟨χ, hχ, h⟩ := exists_hom_of_one_run hinv hpush n hD (RootSet.isComap_comap _ D) t ht'
  subst hχ
  refine ⟨χ, ⟨rfl, (comp_eq_iff_of_one_run hl hE hφ).2 fun _ _ x => ?_⟩, ?_⟩
  · rw [h]
    exact ht x
  · rintro χ' ⟨hc, rfl⟩
    refine RootedChainPoint.Hom.ext' hc fun {D₁ D₂} i i' x => ?_
    obtain rfl := hD D₂
    obtain rfl := i'.eq_comap
    rw [h]
    exact injective_root φ inferInstance hφ
      ((RootedChainPoint.Hom.comp_root χ' φ e i hφ x).symm.trans (ht x).symm)

include hinv hpush hmul hcomp in
/-- **Morphisms to a chain of two steps with roots** are morphisms of chains with morphisms to its
two images, one that joins the steps and one that keeps one of them. -/
theorem existsUnique_hom_of_images {D₁ D₂ D₃ S : RootSet B.chain.operation}
    (hB : IsStepPair D₁ D₂ D₃) (hS : S = D₁ ∨ S = D₂) {V V' : RootedChainPoint.{u, w} k H X}
    (φ : B ⟶ V) (ψ : B ⟶ V') [IsIso (RootedChainPoint.Hom.chain φ).map]
    [IsIso (RootedChainPoint.Hom.chain ψ).map] {E : RootSet V.chain.operation}
    {F : RootSet V'.chain.operation} (hE : ∀ E', E' = E) (hF : ∀ F', F' = F)
    (hφ : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D₃ E)
    (hψ : RootSet.IsComap (RootedChainPoint.Hom.chain ψ).operation S F) (l : A ⟶ V) (l' : A ⟶ V')
    (hl : ChainPoint.Hom.comp n (RootedChainPoint.Hom.chain φ) = RootedChainPoint.Hom.chain l)
    (hl' : ChainPoint.Hom.comp n (RootedChainPoint.Hom.chain ψ) = RootedChainPoint.Hom.chain l') :
    ∃! χ : A ⟶ B, RootedChainPoint.Hom.chain χ = n ∧ χ ≫ φ = l ∧ χ ≫ ψ = l' := by
  have e : RootSet.IsComap (RootedChainPoint.Hom.chain l).operation
      (RootSet.comap (ChainPoint.Hom.operation n) D₃) E := hl ▸ (RootSet.isComap_comap _ D₃).comp hφ
  have e' : RootSet.IsComap (RootedChainPoint.Hom.chain l').operation
      (RootSet.comap (ChainPoint.Hom.operation n) S) F := hl' ▸ (RootSet.isComap_comap _ S).comp hψ
  obtain ⟨t, ht, ht'⟩ := exists_root_of_image hinv hpush n φ l hl hφ e
  obtain ⟨r, hr, hr'⟩ := exists_root_of_image hinv hpush n ψ l' hl' hψ e'
  obtain ⟨χ, ⟨hχ, h, h₃⟩, hu⟩ := existsUnique_hom_of_step hinv hpush hmul hcomp n hB hS hr' ht'
  subst hχ
  refine ⟨χ, ⟨rfl, (comp_eq_iff_of_one_run hl hE hφ).2 fun _ _ x => ?_,
    (comp_eq_iff_of_one_run hl' hF hψ).2 fun _ _ x => ?_⟩, ?_⟩
  · rw [h₃]
    exact ht x
  · rw [h]
    exact hr x
  · rintro χ' ⟨hc, rfl, rfl⟩
    exact hu χ' ⟨hc, fun i x => injective_root ψ inferInstance hψ
        ((RootedChainPoint.Hom.comp_root χ' ψ e' i hψ x).symm.trans (hr x).symm),
      fun i x => injective_root φ inferInstance hφ
        ((RootedChainPoint.Hom.comp_root χ' φ e i hφ x).symm.trans (ht x).symm)⟩

end Morphisms

/-- Two maps from an operation whose runs are two steps and their union to operations with one run:
one joins the steps, the other keeps one of them. -/
structure IsStepSpan {ρ σ σ' : FactorisationOperation.{w}} (f : ρ ⟶ σ) (g : ρ ⟶ σ') : Prop where
  exists_runs : ∃ (D₁ D₂ D₃ S : RootSet ρ) (E : RootSet σ) (F : RootSet σ'),
    IsStepPair D₁ D₂ D₃ ∧ (S = D₁ ∨ S = D₂) ∧ (∀ E', E' = E) ∧ (∀ F', F' = F) ∧
      RootSet.IsComap f D₃ E ∧ RootSet.IsComap g S F

include hinv hpush hmul hcomp in
/-- Morphisms of chains of two steps with images that lift to chains with roots are lifted. -/
theorem existsUnique_hom_of_isStepSpan {c c' : ChainPoint.{u, w} X (hopfGroup k H)}
    {A B V V' : RootedChainPoint.{u, w} k H X} (hA : A.chain = c) (hB : B.chain = c') (n : c ⟶ c')
    {f : c' ⟶ V.chain} {g : c' ⟶ V'.chain} [IsIso (ChainPoint.Hom.map f)]
    [IsIso (ChainPoint.Hom.map g)]
    (h : IsStepSpan (ChainPoint.Hom.operation f) (ChainPoint.Hom.operation g)) {φ : B ⟶ V}
    {ψ : B ⟶ V'} (hφ : (RootedChainPoint.toChain k H X).map φ = eqToHom hB ≫ f)
    (hψ : (RootedChainPoint.toChain k H X).map ψ = eqToHom hB ≫ g) {l : A ⟶ V} {l' : A ⟶ V'}
    (hl : (RootedChainPoint.toChain k H X).map l = eqToHom hA ≫ n ≫ f)
    (hl' : (RootedChainPoint.toChain k H X).map l' = eqToHom hA ≫ n ≫ g) :
    ∃! χ : A ⟶ B, (RootedChainPoint.toChain k H X).map χ = eqToHom hA ≫ n ≫ eqToHom hB.symm ∧
      χ ≫ φ = l ∧ χ ≫ ψ = l' := by
  subst hA hB
  obtain rfl : RootedChainPoint.Hom.chain φ = f := hφ.trans (Category.id_comp f)
  obtain rfl : RootedChainPoint.Hom.chain ψ = g := hψ.trans (Category.id_comp g)
  obtain ⟨D₁, D₂, D₃, S, E, F, hD, hS, hE, hF, h₃, h'⟩ := h.exists_runs
  have key := existsUnique_hom_of_images hinv hpush hmul hcomp n hD hS φ ψ hE hF h₃ h' l l'
    (hl.trans (Category.id_comp _)).symm (hl'.trans (Category.id_comp _)).symm
  have e : eqToHom rfl ≫ n ≫ eqToHom rfl = n := (Category.id_comp _).trans (Category.comp_id n)
  exact e.symm ▸ key

include hinv hpush hmul hcomp in
/-- **A functor to chains of two steps whose images have roots is one to chains with roots.** -/
theorem exists_functor_of_images {𝒢 : Type*} [Category 𝒢]
    (I : 𝒢 ⥤ ChainPoint.{u, w} X (hopfGroup k H)) (V V' : 𝒢 ⥤ RootedChainPoint.{u, w} k H X)
    (f : I ⟶ V ⋙ RootedChainPoint.toChain k H X) (g : I ⟶ V' ⋙ RootedChainPoint.toChain k H X)
    (hf : ∀ a, IsIso (ChainPoint.Hom.map (f.app a)))
    (hg : ∀ a, IsIso (ChainPoint.Hom.map (g.app a)))
    (h : ∀ a, IsStepSpan (ChainPoint.Hom.operation (f.app a))
      (ChainPoint.Hom.operation (g.app a))) :
    ∃ (J : 𝒢 ⥤ RootedChainPoint.{u, w} k H X) (e : J ⋙ RootedChainPoint.toChain k H X = I)
      (φ : J ⟶ V) (ψ : J ⟶ V'),
      Functor.whiskerRight φ (RootedChainPoint.toChain k H X) = eqToHom e ≫ f ∧
        Functor.whiskerRight ψ (RootedChainPoint.toChain k H X) = eqToHom e ≫ g := by
  refine exists_functor_of_lifts (RootedChainPoint.toChain k H X) f g (fun a => ?_)
    fun {A B a b} hA hB n {φ ψ} hφ hψ {l l'} hl hl' => ?_
  · obtain ⟨D₁, D₂, D₃, S, E, F, hD, hS, hE, hF, h₃, h'⟩ := (h a).exists_runs
    let f' : I.obj a ⟶ (V.obj a).chain := f.app a
    let g' : I.obj a ⟶ (V'.obj a).chain := g.app a
    have : IsIso (ChainPoint.Hom.map f') := hf a
    have : IsIso (ChainPoint.Hom.map g') := hg a
    exact exists_rooted_of_images hinv hpush hmul hD hS f' g' hE hF h₃ h'
  · let f' : I.obj b ⟶ (V.obj b).chain := f.app b
    let g' : I.obj b ⟶ (V'.obj b).chain := g.app b
    have : IsIso (ChainPoint.Hom.map f') := hf b
    have : IsIso (ChainPoint.Hom.map g') := hg b
    exact existsUnique_hom_of_isStepSpan hinv hpush hmul hcomp hA hB n (f := f') (g := g') (h b)
      hφ hψ hl hl'

end SatakeTheory

end
