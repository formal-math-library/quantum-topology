import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SmoothRetract
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.DiscreteTargets
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Mathlib.RingTheory.Etale.Descent

/-!
# Smoothness descends along étale coverings

Let `l → x` and `l → b` be maps out of the initial vertex of a left fibration over animated
algebras, the second over an étale covering, and let `w` be the coproduct of `b` and `x`.  If
`b → w` is smooth then so is `l → x`: the map `x → w` is smooth and faithfully flat, so flatness
cancels, and `π₀ w` retracts onto the tensor product, so smoothness on `π₀` descends.  Hence an
affine map whose base changes are smooth after an étale covering of every point has smooth base
changes.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, 2.4.

## Main results

* `DerivedGeometry.isSmooth_of_etaleCovering_coproduct`: descent for one map.
* `DerivedGeometry.isAffineMorphismWith_of_locally_smooth`: descent for affine maps.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne

/-- A semilinear map is a base change when followed by one along a faithfully flat map the
composite is one. -/
theorem LinearMap.IsSemilinearBaseChange.of_comp_faithfullyFlat {R S T M N O : Type u}
    [CommRing R] [CommRing S] [CommRing T] {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T}
    [RingHomCompTriple φ ψ χ] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup O] [Module T O] {f : M →ₛₗ[φ] N} {g : N →ₛₗ[ψ] O} (hψ : ψ.FaithfullyFlat)
    (hg : g.IsSemilinearBaseChange)
    (hgf : (g.comp f : M →ₛₗ[χ] O).IsSemilinearBaseChange) : f.IsSemilinearBaseChange := by
  obtain rfl : ψ.comp φ = χ := RingHomCompTriple.comp_eq
  unfold LinearMap.IsSemilinearBaseChange at hg hgf ⊢
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module R N := Module.compHom N φ
  let _ : Module S O := Module.compHom O ψ
  let _ : Module R O := Module.compHom O (ψ.comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat S T := hψ
  let f' : M →ₗ[R] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x }
  let g' : N →ₗ[S] O :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  let h' : M →ₗ[R] O :=
    { toFun := g.comp f, map_add' := map_add (g.comp f),
      map_smul' := fun a x => (g.comp f).map_smulₛₗ a x }
  change IsBaseChange S f'
  let L : S ⊗[R] M →ₗ[S] N := LinearMap.liftBaseChange S f'
  let j : M →ₗ[R] T ⊗[S] (S ⊗[R] M) :=
    ((TensorProduct.mk S T (S ⊗[R] M) 1).restrictScalars R).comp (TensorProduct.mk R S M 1)
  have hj : IsBaseChange T j :=
    (TensorProduct.isBaseChange R M S).comp (TensorProduct.isBaseChange S (S ⊗[R] M) T)
  have hg' : IsBaseChange T g' := hg
  have hh' : IsBaseChange T h' := hgf
  have key : (hg'.equiv : T ⊗[S] N →ₗ[T] O) ∘ₗ L.baseChange T =
      ((hj.equiv.symm.trans hh'.equiv : T ⊗[S] (S ⊗[R] M) ≃ₗ[T] O) :
        T ⊗[S] (S ⊗[R] M) →ₗ[T] O) := hj.algHom_ext _ _ fun m => by
    have hjm : j m = (1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m) := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [IsBaseChange.equiv_symm_apply hj m, IsBaseChange.equiv_tmul, one_smul, hjm,
      LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul, IsBaseChange.equiv_tmul,
      one_smul]
    rfl
  have hL : Function.Bijective L := by
    refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective S T L).1 ?_
    have hb : Function.Bijective (fun x => hg'.equiv (L.baseChange T x)) := by
      rw [show (fun x => hg'.equiv (L.baseChange T x)) =
        (hj.equiv.symm.trans hh'.equiv : T ⊗[S] (S ⊗[R] M) ≃ₗ[T] O) from
          funext fun x => LinearMap.congr_fun key x]
      exact LinearEquiv.bijective _
    exact (Function.Bijective.of_comp_iff' hg'.equiv.bijective _).1 hb
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective L hL) fun m => ?_
  change L ((1 : S) ⊗ₜ m) = f' m
  rw [LinearMap.liftBaseChange_tmul, one_smul]

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A square whose maps to every cocone factor through its corner descends smoothness along a
faithfully flat side, and the opposite side is surjective on spectra. -/
theorem smooth_and_surjective_comap_of_factors {A A' B B' : CommAlgCat.{u} k} (α : A ⟶ A')
    (γ : A ⟶ B) (β : A' ⟶ B') (g : B ⟶ B') (hsq : α ≫ β = γ ≫ g)
    (hα : α.hom.toRingHom.FaithfullyFlat) (hβ : β.hom.toRingHom.Smooth)
    (hu : ∀ (T : CommAlgCat.{u} k) (p : A' ⟶ T) (q : B ⟶ T), α ≫ p = γ ≫ q →
      ∃ u : B' ⟶ T, β ≫ u = p ∧ g ≫ u = q) :
    γ.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap g.hom.toRingHom) := by
  let _ : Algebra A A' := α.hom.toRingHom.toAlgebra
  let _ : Algebra A B := γ.hom.toRingHom.toAlgebra
  let _ : Algebra A' B' := β.hom.toRingHom.toAlgebra
  let _ : Algebra A B' := (α ≫ β).hom.toRingHom.toAlgebra
  have : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq fun c => (α.hom.commutes c).symm
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (γ.hom.commutes c).symm
  have : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.FaithfullyFlat A A' := hα
  have : Algebra.Smooth A' B' := hβ
  let p : A' →ₐ[k] A' ⊗[A] B := Algebra.TensorProduct.includeLeft
  let q : B →ₐ[k] A' ⊗[A] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).restrictScalars k
  obtain ⟨u, hu₁, hu₂⟩ := hu (CommAlgCat.of k (A' ⊗[A] B)) (CommAlgCat.ofHom p)
    (CommAlgCat.ofHom q) (CommAlgCat.hom_ext (AlgHom.ext fun a =>
      (Algebra.TensorProduct.tmul_one_eq_one_tmul a : _)))
  let gA : B →ₐ[A] B' :=
    { g.hom.toRingHom with
      commutes' := fun a => (congrArg (fun φ : A ⟶ B' => φ.hom a) hsq).symm }
  let φ : A' ⊗[A] B →ₐ[A'] B' :=
    Algebra.TensorProduct.lift (Algebra.ofId A' B') gA fun _ _ => Commute.all _ _
  let u' : B' →ₐ[A'] A' ⊗[A] B :=
    { u.hom.toRingHom with
      commutes' := fun a => congrArg (fun φ : A' ⟶ CommAlgCat.of k (A' ⊗[A] B) => φ.hom a) hu₁ }
  have hφu : u'.comp φ = AlgHom.id A' _ := Algebra.TensorProduct.ext' fun a b => by
    change u.hom (algebraMap A' B' a * g.hom b) = a ⊗ₜ b
    rw [map_mul]
    refine (congrArg₂ (· * ·)
      (congrArg (fun φ : A' ⟶ CommAlgCat.of k (A' ⊗[A] B) => φ.hom a) hu₁)
      (congrArg (fun φ : B ⟶ CommAlgCat.of k (A' ⊗[A] B) => φ.hom b) hu₂)).trans ?_
    change (a ⊗ₜ[A] (1 : B)) * ((1 : A') ⊗ₜ[A] b) = a ⊗ₜ b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have : Algebra.Smooth A' (A' ⊗[A] B) := Algebra.Smooth.of_retract φ u' hφu
  refine ⟨Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat (R := A) (S := B) A', ?_⟩
  have hq : Function.Surjective (PrimeSpectrum.comap q.toRingHom) := by
    let e : B ⊗[A] A' →+* A' ⊗[A] B := (Algebra.TensorProduct.comm A B A').toRingEquiv.toRingHom
    have he : Function.Surjective (PrimeSpectrum.comap e) :=
      (PrimeSpectrum.comapEquiv (Algebra.TensorProduct.comm A B A').toRingEquiv).symm.surjective
    have hi : Function.Surjective (PrimeSpectrum.comap (algebraMap B (B ⊗[A] A'))) :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat
    rw [show q.toRingHom = e.comp (algebraMap B (B ⊗[A] A')) from rfl, PrimeSpectrum.comap_comp]
    exact hi.comp he
  intro P
  obtain ⟨Q, rfl⟩ := hq P
  refine ⟨PrimeSpectrum.comap u.hom.toRingHom Q, ?_⟩
  rw [← Function.comp_apply (f := PrimeSpectrum.comap g.hom.toRingHom),
    ← PrimeSpectrum.comap_comp]
  exact congrArg (fun φ => PrimeSpectrum.comap φ Q)
    (congrArg (fun φ : B ⟶ CommAlgCat.of k (A' ⊗[A] B) => φ.hom.toRingHom) hu₂)

namespace animatedAlgebras

open _root_.DerivedGeometry.animatedAlgebras

variable {x y z : (animatedAlgebras k) _⦋0⦌} {e₀₁ : SSet.Edge x y} {e₁₂ : SSet.Edge y z}
  {e₀₂ : SSet.Edge x z}

/-- **A map followed by a faithfully flat one is smooth if it is smooth on `π₀` and the composite
is flat.** -/
theorem IsSmooth.of_comp_faithfullyFlat (s : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (h₀₁ : (piZeroMap e₀₁.edge).Smooth) (h₁₂ : IsFaithfullyFlat e₁₂.edge)
    (h₀₂ : IsFlat e₀₂.edge) : IsSmooth e₀₁.edge := by
  let σ : (animatedAlgebras k).obj (op ⦋2⦌) := s.simplex
  rw [← s.d₂] at h₀₁ ⊢
  rw [← s.d₀] at h₁₂
  rw [← s.d₁] at h₀₂
  let l₀ : (0 : Fin 3) ≤ 1 := Fin.zero_le _
  let l₁ : (1 : Fin 3) ≤ 2 := Fin.le_last _
  have h₂ := (isFlat_map_iff σ (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2) rfl rfl
    (l₀.trans l₁)).1 h₀₂
  have h₁ := (isFlat_map_iff σ (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2) rfl rfl
    l₁).1 h₁₂.1
  have hff : ((piZeroChain σ).map (homOfLE l₁)).hom.toRingHom.FaithfullyFlat :=
    (piZeroMap_map_iff (SimplexCategory.δ 0).op σ (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)
      (i' := (1 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl l₁).1 h₁₂.2
  have hsm : ((piZeroChain σ).map (homOfLE l₀)).hom.toRingHom.Smooth :=
    (piZeroMap_map_iff (SimplexCategory.δ 2).op σ (P := fun f => f.Smooth)
      RingHom.Smooth.respectsIso (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)
      (i' := (0 : Fin 3)) (j' := (1 : Fin 3)) rfl rfl l₀).1 h₀₁
  refine (isSmooth_map_iff σ (SimplexCategory.δ 2).op (i := (0 : Fin 3)) (j := 1) rfl rfl l₀).2
    ⟨⟨hsm.flat, fun n => ?_⟩, hsm⟩
  have hcomp := (piZeroChain σ).map_comp (homOfLE l₀) (homOfLE l₁)
  have : RingHomCompTriple ((piZeroChain σ).map (homOfLE l₀)).hom.toRingHom
      ((piZeroChain σ).map (homOfLE l₁)).hom.toRingHom
      ((piZeroChain σ).map (homOfLE (l₀.trans l₁))).hom.toRingHom :=
    ⟨(congrArg (·.hom.toRingHom) hcomp).symm⟩
  have e : homotopyGroupMap n σ (l₀.trans l₁) =
      (homotopyGroupMap n σ l₁).comp (homotopyGroupMap n σ l₀) :=
    LinearMap.ext fun t => Subtype.ext
      (congrArg (·.hom t.1) ((sphereClasses n σ).map_comp (homOfLE l₀) (homOfLE l₁)))
  exact LinearMap.IsSemilinearBaseChange.of_comp_faithfullyFlat hff (h₁.2 n) (e ▸ h₂.2 n)

end animatedAlgebras

open CategoryTheory.Limits
open SatakeTheory.RankOne.DerivedGeometry.Prestack (isSmooth_δ_one)

variable [Algebra ℚ k] {L U₁ U₂ : SSet.{u + 1}} {r : L ⟶ animatedAlgebras k} {f₁ : U₁ ⟶ L}
  {f₂ : U₂ ⟶ L}

/-- **Smoothness descends along an étale covering**: if `l → f₁ u₁` is over an étale covering and
the leg from `f₁ u₁` to the coproduct with `f₂ c` is smooth, then `l → f₂ c` is smooth. -/
theorem isSmooth_of_etaleCovering_coproduct (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) (hf₁ : leftFibrations f₁) (hf₂ : leftFibrations f₂) {l : L _⦋0⦌}
    (hl : IsStronglyInitial l) {u₁ : U₁ _⦋0⦌} (hu₁ : IsStronglyInitial u₁) {c : U₂ _⦋0⦌}
    (hc : IsStronglyInitial c) (e : SSet.Edge l (f₁.app _ u₁))
    (he : r.app _ e.edge ∈ etaleCoverings k) {v : (pullback f₁ f₂ : SSet.{u + 1}) _⦋0⦌}
    (hv : IsStronglyInitial v) (i : SSet.Edge u₁ ((pullback.fst f₁ f₂).app _ v))
    (hi : animatedAlgebras.IsSmooth (r.app _ (f₁.app _ i.edge))) (d : SSet.Edge l (f₂.app _ c)) :
    animatedAlgebras.IsSmooth (r.app _ d.edge) := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  have := hf₁.innerFibration
  have : Quasicategory U₁ := quasicategory_of_innerFibration f₁
  have := hf₂.innerFibration
  have : Quasicategory U₂ := quasicategory_of_innerFibration f₂
  let π := animatedAlgebras.piZero k
  have pc : ∀ {x x' x'' : L _⦋0⦌} {a : SSet.Edge x x'} {a' : SSet.Edge x' x''}
      {a'' : SSet.Edge x x''}, SSet.Edge.CompStruct a a' a'' →
      pointMap π r a ≫ pointMap π r a' = pointMap π r a'' :=
    fun t => nerve.homEquiv_comp (t.map (r ≫ π))
  obtain ⟨kk⟩ := hc.nonempty_edge ((pullback.snd f₁ f₂).app _ v)
  let w := f₁.app _ ((pullback.fst f₁ f₂).app _ v)
  let J : SSet.Edge (f₂.app _ c) w := (kk.map f₂).ofEq rfl (snd_app_pullback v)
  let I : SSet.Edge (f₁.app _ u₁) w := i.map f₁
  obtain ⟨D⟩ := hl.nonempty_edge w
  obtain ⟨t₁⟩ := hl.nonempty_compStruct e I D
  obtain ⟨t₂⟩ := hl.nonempty_compStruct d J D
  -- the leg from `f₂ c` is smooth, being a base change of the covering
  have hJ : animatedAlgebras.IsSmooth (r.app _ J.edge) := by
    have h₁ := isAffineMorphismWith_of_isSmooth hT hr hf₁ hl hu₁ e
      (animatedAlgebras.IsEtale.isSmooth he.1)
    obtain ⟨v₀, e₂, hv₀, hsm⟩ := h₁.exists_edge_pullback isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge hr hf₂ hc
    let v₁ := (pullbackSymmetry f₂ f₁).hom.app _ v₀
    have hv₁ : IsStronglyInitial v₁ := (isStronglyInitial_app_iff_of_isIso _ _).2 hv₀
    have hs : (pullback.fst f₂ f₁).app _ v₀ = (pullback.snd f₁ f₂).app _ v₁ := by
      rw [show (pullback.snd f₁ f₂).app _ v₁ =
        ((pullbackSymmetry f₂ f₁).hom ≫ pullback.snd f₁ f₂).app _ v₀ from rfl,
        pullbackSymmetry_hom_comp_snd]
    obtain ⟨μ⟩ := hv₁.nonempty_edge v
    have hμ := ((hv₁.isInvertibleEdge hv μ).map (pullback.snd f₁ f₂)).map f₂ |>.map r
    obtain ⟨t⟩ := hc.nonempty_compStruct (e₂.ofEq rfl hs) (μ.map (pullback.snd f₁ f₂)) kk
    have h := animatedAlgebras.IsSmooth.comp (e₀₁ := ((e₂.ofEq rfl hs).map f₂).map r)
      (e₀₂ := (kk.map f₂).map r) ((t.map f₂).map r) hsm
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ hμ)
    exact h
  have hD : animatedAlgebras.IsSmooth (r.app _ D.edge) :=
    animatedAlgebras.IsSmooth.comp (e₀₁ := e.map r) (e₁₂ := I.map r) (e₀₂ := D.map r)
      (t₁.map r) (animatedAlgebras.IsEtale.isSmooth he.1) hi
  -- the square on `π₀`, whose cocones factor through its corner
  obtain ⟨hγ, hg⟩ := smooth_and_surjective_comap_of_factors (pointMap π r e) (pointMap π r d)
    (pointMap π r I) (pointMap π r J) ((pc t₁).trans (pc t₂).symm)
    ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (e.map r)).2 he.2.2)
    ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.Smooth)
      RingHom.Smooth.respectsIso (I.map r)).2 hi.2) fun T p q hpq => by
    obtain ⟨z, hz, pz, hpz⟩ := exists_edge_discretePoint hr (f₂.app _ c) q
    let ι := (DiscretePoint.ringIso (p := r) ⟨z, T, hz⟩)
    obtain ⟨lz⟩ := hl.nonempty_edge z
    obtain ⟨s⟩ := hl.nonempty_compStruct d pz lz
    have hzd : r.app _ z ∈ discreteAnimatedObjects k :=
      Set.mem_of_eq_of_mem hz (ofAlgebraFunctor_mem_discreteAnimatedObjects (k := k) _)
    obtain ⟨qz, hqz⟩ := exists_edge_pointMap_eq hr hl hzd e lz (p ≫ ι.inv)
      (by rw [reassoc_of% hpq, ← pc s, ← hpz, Category.assoc]; simp [ι, π])
    obtain ⟨t, ⟨ht₁, ht₂⟩, -⟩ := existsUnique_of_isStronglyInitial_pullback hf₁ hf₂ hu₁ hc hv
      (edgeClass i) (edgeClass kk) z (edgeClass qz) (edgeClass pz)
    obtain ⟨te, rfl⟩ := TwoCells.exists_homMk_eq t
    obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff I te qz).2 ht₁
    have hJc : imageClass f₂ (edgeClass kk) ≫ eqToHom (congrArg hoObj (snd_app_pullback v)) =
        edgeClass J :=
      (edgeClass_comp_eqToHom (kk.map f₂) J rfl rfl (snd_app_pullback v)).trans
        (Category.id_comp _)
    obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff J te pz).2
      ((congrArg (· ≫ _) hJc).symm.trans ht₂)
    refine ⟨pointMap π r te ≫ ι.hom, ?_, ?_⟩
    · rw [← Category.assoc, pc s₁, hqz, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [← Category.assoc, pc s₂, hpz]
  refine animatedAlgebras.IsSmooth.of_comp_faithfullyFlat (e₀₁ := d.map r) (e₁₂ := J.map r)
    (e₀₂ := D.map r) (t₂.map r)
    ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.Smooth)
      RingHom.Smooth.respectsIso (d.map r)).1 hγ)
    ⟨hJ.1, (animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (J.map r)).1
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
        ⟨(animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.Flat)
          RingHom.Flat.respectsIso (J.map r)).2 hJ.2.flat, hg⟩)⟩ hD.1

/-- **An affine map whose base changes are smooth after étale coverings has smooth base
changes.** -/
theorem isAffineMorphismWith_of_locally_smooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k} (hq : leftFibrations q) {f : X ⟶ Y}
    (hf : leftFibrations f) (hfa : IsAffineMorphism f)
    (hloc : ∀ y : Y _⦋0⦌, ∃ (y' : Y _⦋0⦌) (e : SSet.Edge y y'),
      q.app _ e.edge ∈ etaleCoverings k ∧ ∃ (T : SSet.{u + 1}) (π : T ⟶ Y) (s : T _⦋0⦌),
        leftFibrations π ∧ IsStronglyInitial s ∧ π.app _ s = y' ∧
          ∃ (v : (pullback π f : SSet.{u + 1}) _⦋0⦌)
            (i : SSet.Edge s ((pullback.fst π f).app _ v)),
            IsStronglyInitial v ∧ animatedAlgebras.IsSmooth (q.app _ (π.app _ i.edge))) :
    IsAffineMorphismWith q {e | animatedAlgebras.IsSmooth e} f := by
  have := animatedAlgebras.quasicategory k
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have := hf.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration f
  refine isAffineMorphismWith_of_forall isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
    hq (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hq) fun y => ?_
  obtain ⟨y', e, he, T, π, s, hπ, hs, rfl, v, i, hv, hi⟩ := hloc y
  obtain ⟨l, hl, hly⟩ := exists_slice_vertex y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have := hτ.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ Y)) := quasicategory_of_innerFibration τ
  obtain ⟨c, hc⟩ := hfa.exists_isStronglyInitial_pullback hτ hl
  obtain ⟨d⟩ := hl.nonempty_edge ((pullback.fst τ f).app _ c)
  refine ⟨_, τ, l, c, d, hτ, hl, hly, hc, ?_⟩
  -- lift the covering to the slice
  obtain ⟨b, e', hb, he'⟩ := SSet.leftFibrations.exists_edge_lift (q := τ) hτ l
    (e.ofEq hly.symm rfl)
  obtain ⟨u₁, hu₁, hub⟩ := exists_slice_vertex b
  let σ := altSlice.forget (SSet.const b : Δ[0] ⟶ altSlice (SSet.const y : Δ[0] ⟶ Y))
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hστ : leftFibrations (σ ≫ τ) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hτ
  have hστb : (σ ≫ τ).app _ u₁ = π.app _ s :=
    (congrArg (τ.app _) hub).trans hb
  -- move the hypothesis to the slice under the lift
  obtain ⟨g, hg, hgs⟩ := leftFibrations.exists_map_of_isStronglyInitial hστ π hs u₁ hστb
  let m : pullback π f ⟶ pullback (σ ≫ τ) f :=
    pullback.lift (pullback.fst π f ≫ g) (pullback.snd π f)
      (by rw [Category.assoc, hg, pullback.condition])
  have hmv : IsStronglyInitial (m.app _ v) :=
    isStronglyInitial_pullbackMap hπ hστ hg hs (hgs.symm ▸ hu₁) hv
  let n := (pullbackRightPullbackFstIso τ f σ).inv
  have hn : n ≫ pullback.fst σ (pullback.fst τ f) = pullback.fst (σ ≫ τ) f :=
    pullbackRightPullbackFstIso_inv_fst τ f σ
  have hmfst : (pullback.fst σ (pullback.fst τ f)).app _ (n.app _ (m.app _ v)) =
      g.app _ ((pullback.fst π f).app _ v) := by
    change ((m ≫ n) ≫ pullback.fst σ (pullback.fst τ f)).app _ v = _
    rw [Category.assoc, hn, pullback.lift_fst]
    rfl
  have hfst : leftFibrations (pullback.fst τ f) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) τ f hf
  refine isSmooth_of_etaleCovering_coproduct hT
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp τ q hτ hq) hσ hfst hl hu₁ hc
    (e'.ofEq rfl hub.symm) ?_ ((isStronglyInitial_app_iff_of_isIso n _).2 hmv)
    ((i.map g).ofEq hgs hmfst.symm) ?_ d
  · rw [NatTrans.comp_app_apply]
    exact (congrArg (fun z => q.app _ z ∈ etaleCoverings k) he').mpr he
  · rw [NatTrans.comp_app_apply]
    exact (congrArg (fun z => animatedAlgebras.IsSmooth (q.app _ z))
      (congrArg (fun φ : T ⟶ Y => φ.app _ i.edge) hg)).mpr hi

end SatakeTheory.RankOne.DerivedGeometry

end
