import Canon.Bridge.Proofs.LinkHomology.Square
import Canon.Lemmas.SharedLemmasB.ReducedSingularCohomology
import Canon.Lemmas.Links3.Proofs.Algebra.ModuleHomology
import Canon.Lemmas.Links3.Proofs.Topology.StableEquivalence
import Canon.Other.Proofs.LinkHomology.Spectrum.ModTwoCohomology

/-!
# Reduced singular cohomology of based spaces

A proof of the library defines the reduced cohomology of a based space by the cochains that vanish
at the base point: with integral coefficients as the homology of a kernel of complexes, modulo two
by functions of singular simplices. The first is the official cohomology relative to the base point,
and so it gives the reduced cohomology of the official formal suspensions; the second is the
official reduced cohomology, which is built from the augmented singular chains without a base point.

## Main results

* `Published3.Links.ReducedCohomology.exists_linearEquiv_reducedCohomology`: integral coefficients.
* `Published3.Links.ReducedCohomology.nonempty_linearEquiv_cohomology`: formal desuspensions.
* `Published3.Links.ReducedCohomology.exists_linearEquiv_reducedCohomologyModTwo`: coefficients
  modulo two.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Canon.LinkHomology Simplicial Opposite Limits

namespace Published3.Links.ReducedCohomology

section Integral

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X)

/-- The restriction of integral singular cochains to the base point. -/
abbrev restrictToPoint : singularCochainFunctor.obj (op (TopCat.of X)) ⟶
    singularCochainFunctor.obj (op (TopCat.of PUnit.{1})) :=
  singularCochainFunctor.map (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀)).op

/-- The values on the singular simplices of an integral singular cochain. -/
def cochainValues (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularCochainFunctor.obj (op (TopCat.of X))).X n →ₗ[ℤ] singularCochain X ℤ n :=
  SharedLemmasB.ReducedSingularCohomology.value (ModuleCat.of ℤ ℤ) (TopCat.of X) n

/-- An integral singular cochain is the same as a function of the singular simplices. -/
theorem cochainValues_bijective (n : ℕ) : Function.Bijective (cochainValues X n) :=
  SharedLemmasB.ReducedSingularCohomology.value_bijective (ModuleCat.of ℤ ℤ) (TopCat.of X) n

/-- The differential of cochains is the coboundary of functions of singular simplices. -/
theorem cochainValues_d (n : ℕ) (x : (singularCochainFunctor.obj (op (TopCat.of X))).X n) :
    cochainValues X (n + 1) ((singularCochainFunctor.obj (op (TopCat.of X))).d n (n + 1) x) =
      singularCoboundary ℤ X ℤ n (cochainValues X n x) :=
  SharedLemmasB.ReducedSingularCohomology.value_d _ (TopCat.of X) n x

/-- The pull-back of cochains is that of functions of singular simplices. -/
theorem cochainValues_map (n : ℕ) (f : C(X, Y))
    (y : (singularCochainFunctor.obj (op (TopCat.of Y))).X n) :
    cochainValues X n ((singularCochainFunctor.map (TopCat.ofHom f).op).f n y) =
      singularCochainMap ℤ ℤ n f (cochainValues Y n y) := by
  funext σ
  let g : ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶
    ModuleCat.of ℤ ℤ := y
  have h := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) σ
  have h' := congrArg (fun k => (k ≫ g).hom (1 : ℤ)) h
  exact h'

/-- A cochain restricts to zero on the base point exactly when it is a cochain relative to it. -/
theorem restrictToPoint_eq_zero_iff (n : ℕ)
    (x : (singularCochainFunctor.obj (op (TopCat.of X))).X n) :
    (restrictToPoint x₀).f n x = 0 ↔ cochainValues X n x ∈ relativeCochains ℤ X ℤ {x₀} n := by
  have h1 : ContinuousMap.const PUnit.{1} x₀ = ((ContinuousMap.id X).restrict {x₀}).comp
      (ContinuousMap.const PUnit.{1} ⟨x₀, rfl⟩) := rfl
  have h2 : (ContinuousMap.id X).restrict {x₀} = (ContinuousMap.const PUnit.{1} x₀).comp
      (ContinuousMap.const _ PUnit.unit) := ContinuousMap.ext fun p => p.2
  rw [← (cochainValues_bijective n).1.eq_iff, map_zero, cochainValues_map, relativeCochains,
    LinearMap.mem_ker]
  constructor
  · intro h
    rw [h2, singularCochainMap_comp, LinearMap.comp_apply, h, map_zero]
  · intro h
    rw [h1, singularCochainMap_comp, LinearMap.comp_apply, h, map_zero]

/-- **Reduced cohomology of a based space.** The reduced cohomology with integral coefficients of a
space with a base point is the official cohomology of the space relative to the point. The class of
a cocycle goes to the class of its values on the singular simplices. -/
theorem exists_linearEquiv_reducedCohomology (n : ℕ) :
    ∃ e : Canon.LinkHomology.reducedCohomology X x₀ n ≃ₗ[ℤ] relativeCohomology ℤ X ℤ {x₀} n,
      ∀ (z : (kernel (restrictToPoint x₀)).cycles n) (f : relativeCocycles ℤ X ℤ {x₀} n),
        cochainValues X n ((kernel.ι (restrictToPoint x₀)).f n
          ((kernel (restrictToPoint x₀)).iCycles n z)) = f →
        e ((kernel (restrictToPoint x₀)).homologyπ n z) = Submodule.Quotient.mk f := by
  let φ := restrictToPoint x₀
  let K := kernel φ
  have hex : ∀ m, ((ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)).map
      (HomologicalComplex.eval _ _ m)).Exact :=
    (HomologicalComplex.exact_iff_degreewise_exact _).1
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ))
  have hmem : ∀ m x, φ.f m x = 0 ↔ ∃ y, (kernel.ι φ).f m y = x := fun m x =>
    ⟨fun h => ((ShortComplex.moduleCat_exact_iff _).1 (hex m)) x h, by
      rintro ⟨y, rfl⟩
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kernel.condition φ) m) y⟩
  have hinj : ∀ m, Function.Injective ((kernel.ι φ).f m) := fun m =>
    (ModuleCat.mono_iff_injective _).1
      (inferInstanceAs (Mono ((HomologicalComplex.eval _ _ m).map (kernel.ι φ))))
  let ev : ∀ m, K.X m →ₗ[ℤ] singularCochain X ℤ m := fun m =>
    cochainValues X m ∘ₗ ((kernel.ι φ).f m).hom
  have hev : ∀ m, Function.Injective (ev m) := fun m => (cochainValues_bijective m).1.comp (hinj m)
  have hd : ∀ m y, ev (m + 1) (K.d m (m + 1) y) = singularCoboundary ℤ X ℤ m (ev m y) :=
    fun m y => (congrArg (cochainValues X (m + 1)) (ConcreteCategory.congr_hom
      ((kernel.ι φ).comm m (m + 1)) y).symm).trans (cochainValues_d m _)
  have hrel : ∀ m f, f ∈ relativeCochains ℤ X ℤ {x₀} m ↔ ∃ y, ev m y = f := fun m f => by
    obtain ⟨x, rfl⟩ := (cochainValues_bijective m).2 f
    rw [← restrictToPoint_eq_zero_iff]
    refine (hmem m x).trans (exists_congr fun y => ?_)
    exact (cochainValues_bijective m).1.eq_iff.symm
  have h₃ : ∀ x, ev n x ∈ relativeCoboundaries ℤ X ℤ {x₀} n ↔
      ∃ w, K.d ((ComplexShape.up ℕ).prev n) n w = x := fun x => by
    cases n with
    | zero =>
      rw [CochainComplex.prev_nat_zero, K.shape 0 0 (Nat.succ_ne_zero 0)]
      refine ⟨fun h => ⟨0, hev 0 (Eq.trans ?_ (show ev 0 x = 0 from h).symm)⟩, ?_⟩
      · exact map_zero _
      · rintro ⟨w, rfl⟩
        exact map_zero (ev 0)
    | succ m =>
      rw [CochainComplex.prev_nat_succ]
      constructor
      · rintro ⟨g, hg, h⟩
        obtain ⟨w, rfl⟩ := (hrel m g).1 hg
        exact ⟨w, hev (m + 1) ((hd m w).trans h)⟩
      · rintro ⟨w, rfl⟩
        exact ⟨_, (hrel m _).2 ⟨w, rfl⟩, (hd m w).symm⟩
  have hcoc : ∀ x, ev n x ∈ relativeCocycles ℤ X ℤ {x₀} n ↔ K.d n (n + 1) x = 0 := fun x => by
    refine (and_iff_right ((hrel n _).2 ⟨x, rfl⟩)).trans ?_
    refine (Eq.congr_left (hd n x).symm).trans ?_
    exact map_eq_zero_iff (ev (n + 1)) (hev (n + 1))
  obtain ⟨e, he⟩ := ModuleHomology.exists_linearEquiv_homology K (i := n) rfl
    (CochainComplex.next ℕ n) (ev n) (hev n) (relativeCocycles ℤ X ℤ {x₀} n)
    (relativeCoboundaries ℤ X ℤ {x₀} n)
    (fun f hf => by
      obtain ⟨x, rfl⟩ := (hrel n f).1 hf.1
      exact ⟨x, (hcoc x).1 hf, rfl⟩)
    (fun x hx => ⟨0, by rw [map_zero, sub_zero]; exact (hcoc x).2 hx⟩) fun x _ => h₃ x
  exact ⟨e.symm, fun z f hz => (e.symm_apply_eq).2 (he f z hz).symm⟩

/-- **Reduced cohomology of a formal desuspension.** For a based space with `d` desuspensions it is,
in every integer degree, the official reduced cohomology of the formal suspension of degree `-d`. -/
theorem nonempty_linearEquiv_cohomology (P : DesuspendedSpace) (i : ℤ) :
    Nonempty (P.cohomology i ≃ₗ[ℤ]
      (StableEquivalence.toFormalSuspension P).reducedCohomology ℤ ℤ i) := by
  unfold DesuspendedSpace.cohomology
  generalize hk : i + P.shift = k
  rcases k with k | k
  · obtain ⟨e, -⟩ := exists_linearEquiv_reducedCohomology P.base k
    exact ⟨e.trans (Topology.FormalSuspension.reducedCohomologyEquiv ℤ ℤ
      (StableEquivalence.toFormalSuspension P) (k := k)
        (show (k : ℤ) + -P.shift = i by rw [← Int.ofNat_eq_natCast]; omega)).symm⟩
  · have := Topology.FormalSuspension.subsingleton_reducedCohomology ℤ ℤ
      (StableEquivalence.toFormalSuspension P) (i := i) (show i < -P.shift by omega)
    exact ⟨LinearEquiv.ofBijective (0 : ModuleCat.of ℤ PUnit →ₗ[ℤ] _)
      ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩

end Integral

section ModTwo

variable (X : Type) [TopologicalSpace X] (x₀ : X)

/-- The dual of the augmented singular chains of `X` with coefficients in the field of two elements.
Its term of degree `n + 1` consists of the linear maps from the singular `n`-chains. -/
abbrev dualComplexModTwo : HomologicalComplex (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ).symm :=
  TopCat.dualAugmentedSingularComplex (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of X)

/-- The values on the singular simplices of a linear map from the singular chains. -/
def simplexValues (n : ℕ) :
    (dualComplexModTwo X).X (n + 1) →ₗ[ZMod 2] (Canon.SingularSimplex X n → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm ∘ₗ
    SharedLemmasB.ReducedSingularCohomology.value (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of X) n

/-- A linear map from the singular chains is the same as a function of the singular simplices. -/
theorem simplexValues_bijective (n : ℕ) : Function.Bijective (simplexValues X n) := by
  have h := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
    ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm).bijective.comp
      (SharedLemmasB.ReducedSingularCohomology.value_bijective (ModuleCat.of (ZMod 2) (ZMod 2))
        (TopCat.of X) n)
  exact h

/-- The differential is the coboundary of functions of singular simplices. -/
theorem simplexValues_d (n : ℕ) (x : (dualComplexModTwo X).X (n + 1)) :
    simplexValues X (n + 1) ((dualComplexModTwo X).d (n + 1) (n + 1 + 1) x) =
      modTwoCoboundary X n (simplexValues X n x) :=
  (congrArg toOtherCochain
    (SharedLemmasB.ReducedSingularCohomology.value_d _ (TopCat.of X) n x)).trans
      (toOtherCochain_coboundary _).symm

/-- The differential from the bottom term gives the constant functions of the points. -/
theorem exists_simplexValues_d_zero_iff (f : Canon.SingularSimplex X 0 → ZMod 2) :
    (∃ x, simplexValues X 0 ((dualComplexModTwo X).d 0 (0 + 1) x) = f) ↔ ∃ a, f = fun _ => a := by
  have key : ∀ x : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2),
      simplexValues X 0 ((dualComplexModTwo X).d 0 (0 + 1) x) = fun _ => x.hom (1 : ZMod 2) :=
    fun x => congrArg toOtherCochain
      (SharedLemmasB.ReducedSingularCohomology.value_augmentation _ (TopCat.of X) x)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, key x⟩
  · rintro ⟨a, rfl⟩
    exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) a),
      (key _).trans (funext fun _ => one_smul _ _)⟩

/-- The value of a coboundary on the constant simplex at a point. -/
theorem modTwoCoboundary_const (n : ℕ) (f : Canon.SingularSimplex X n → ZMod 2) :
    modTwoCoboundary X n f (ContinuousMap.const _ x₀) = n * f (ContinuousMap.const _ x₀) := by
  have h : ∀ i : Fin (n + 2), f (Canon.SingularSimplex.face (ContinuousMap.const _ x₀) i) =
      f (ContinuousMap.const _ x₀) := fun _ => rfl
  rw [modTwoCoboundary_apply, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_two,
    show (2 : ZMod 2) = 0 from rfl, add_zero]

/-- The coboundary of a constant function. -/
theorem modTwoCoboundary_constant (n : ℕ) (a : ZMod 2) :
    modTwoCoboundary X n (fun _ => a) = fun _ => n * a := by
  funext σ
  rw [modTwoCoboundary_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_two, show (2 : ZMod 2) = 0 from rfl, add_zero]

/-- The reduced cohomology modulo two of a based space in a degree `n ≥ 0` is the homology of the
dual of the augmented singular chains. -/
theorem exists_linearEquiv_homology_dualComplexModTwo (n : ℕ) :
    ∃ e : reducedCohomologyModTwo X x₀ n ≃ₗ[ZMod 2] (dualComplexModTwo X).homology (n + 1),
      ∀ (f : modTwoCocycles X x₀ n) (z : (dualComplexModTwo X).cycles (n + 1)),
        simplexValues X n ((dualComplexModTwo X).iCycles (n + 1) z) = f →
          e (Submodule.Quotient.mk f) = (dualComplexModTwo X).homologyπ (n + 1) z := by
  refine ModuleHomology.exists_linearEquiv_homology (dualComplexModTwo X) (h := n) (j := n + 1 + 1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl) (simplexValues X n)
    (simplexValues_bijective X n).1 (modTwoCocycles X x₀ n) (modTwoCoboundaries X x₀ n)
    (fun m hm => ?_) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨x, rfl⟩ := (simplexValues_bijective X n).2 m
    refine ⟨x, (simplexValues_bijective X (n + 1)).1 ?_, rfl⟩
    rw [simplexValues_d, map_zero]
    exact hm.2
  · have hf : modTwoCoboundary X n (simplexValues X n x) = 0 := by
      rw [← simplexValues_d, hx, map_zero]
    have hdd : ∀ w, (dualComplexModTwo X).d (n + 1) (n + 1 + 1)
        ((dualComplexModTwo X).d n (n + 1) w) = 0 := fun w =>
      ConcreteCategory.congr_hom ((dualComplexModTwo X).d_comp_d _ _ _) w
    have hd : ∀ w, simplexValues X n (x - (dualComplexModTwo X).d n (n + 1) w) ∈
        LinearMap.ker (modTwoCoboundary X n) := fun w => by
      rw [LinearMap.mem_ker, ← simplexValues_d, map_sub, hx, hdd, sub_zero, map_zero]
    cases n with
    | zero =>
      obtain ⟨w, hw⟩ := (exists_simplexValues_d_zero_iff X _).2
        ⟨simplexValues X 0 x (ContinuousMap.const _ x₀), rfl⟩
      refine ⟨w, ?_, hd _⟩
      rw [SetLike.mem_coe, mem_basedCochains, map_sub, hw]
      exact sub_self _
    | succ m =>
      obtain ⟨w, hw⟩ := (simplexValues_bijective X m).2 fun _ =>
        simplexValues X (m + 1) x (ContinuousMap.const _ x₀)
      refine ⟨w, ?_, hd _⟩
      rw [SetLike.mem_coe, mem_basedCochains, map_sub, Pi.sub_apply, simplexValues_d, hw,
        modTwoCoboundary_constant]
      have h := congrFun hf (ContinuousMap.const _ x₀)
      rw [modTwoCoboundary_const, Pi.zero_apply, Nat.cast_succ, add_mul, one_mul] at h
      rw [ZModModule.sub_eq_add, add_comm]
      exact h
  · cases n with
    | zero =>
      refine Iff.trans ?_ (exists_congr fun w => (simplexValues_bijective X 0).1.eq_iff)
      refine Iff.trans ⟨fun h => ⟨0, h⟩, fun ⟨a, h⟩ => ?_⟩
        (exists_simplexValues_d_zero_iff X _).symm
      have h0 := congrFun h (ContinuousMap.const _ x₀)
      rw [show simplexValues X 0 x (ContinuousMap.const _ x₀) = 0 from hx.1] at h0
      exact h.trans (funext fun _ => h0.symm)
    | succ m =>
      constructor
      · rintro ⟨g, -, hg⟩
        obtain ⟨w, rfl⟩ := (simplexValues_bijective X m).2 g
        exact ⟨w, (simplexValues_bijective X (m + 1)).1 ((simplexValues_d X m w).trans hg)⟩
      · rintro ⟨w, rfl⟩
        rw [simplexValues_d] at hx ⊢
        have h := (modTwoCoboundary_const X x₀ m (simplexValues X m w)).symm.trans hx.1
        refine ⟨simplexValues X m w - fun _ => simplexValues X m w (ContinuousMap.const _ x₀),
          sub_self _, ?_⟩
        rw [map_sub, modTwoCoboundary_constant, h]
        exact sub_zero _

/-- The reduced cohomology class of a cocycle on the singular `n`-chains. -/
def reducedClassModTwo (n : ℕ) (z : (dualComplexModTwo X).cycles (n + 1)) :
    TopCat.reducedCohomology (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of X) n :=
  ((dualComplexModTwo X).extendHomologyIso (ComplexShape.embeddingUpIntGE (-1)) (j := n + 1)
    (by simp)).inv ((dualComplexModTwo X).homologyπ (n + 1) z)

/-- **Reduced cohomology modulo two.** The reduced cohomology modulo two of a space with a base
point is, in every integer degree, the official reduced cohomology of the space. The class of a
cocycle that vanishes at the base point goes to the class of the cocycle with the same values. -/
theorem exists_linearEquiv_reducedCohomologyModTwo :
    ∃ e : ∀ n : ℤ, reducedCohomologyModTwo X x₀ n ≃ₗ[ZMod 2]
        TopCat.reducedCohomology (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of X) n,
      ∀ (n : ℕ) (f : modTwoCocycles X x₀ n) (z : (dualComplexModTwo X).cycles (n + 1)),
        simplexValues X n ((dualComplexModTwo X).iCycles (n + 1) z) = f →
          e n (Submodule.Quotient.mk f) = reducedClassModTwo X n z := by
  choose e he using exists_linearEquiv_homology_dualComplexModTwo X x₀
  have hneg : ∀ k : ℕ, IsZero (TopCat.reducedCohomology (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.of X) (Int.negSucc k)) := fun k => by
    have : Nonempty (TopCat.of X) := ⟨x₀⟩
    cases k with
    | zero => exact ((HomologicalComplex.extend_exactAt_iff _ _ (j := 0) rfl).2
        (TopCat.exactAt_zero_dualAugmented _ _ _)).isZero_homology
    | succ k => exact (HomologicalComplex.extend_exactAt _ _ _
        ((ComplexShape.notMem_range_embeddingUpIntGE_iff (-1) _).2 (by omega))).isZero_homology
  refine ⟨fun n => match n with
    | .ofNat k => (e k).trans ((dualComplexModTwo X).extendHomologyIso
        (ComplexShape.embeddingUpIntGE (-1)) (j := k + 1) (by simp)).symm.toLinearEquiv
    | .negSucc k =>
      have := ModuleCat.subsingleton_of_isZero (hneg k)
      LinearEquiv.ofBijective (0 : ModuleCat.of (ZMod 2) PUnit →ₗ[ZMod 2] _)
        ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩, fun n f z hz => ?_⟩
  exact congrArg ((dualComplexModTwo X).extendHomologyIso _ _).inv (he n f z hz)

end ModTwo

end Published3.Links.ReducedCohomology
