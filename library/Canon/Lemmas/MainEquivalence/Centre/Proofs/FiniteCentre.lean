import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.MainEquivalence.Groups.DerivedLevi
import Canon.Lemmas.MainEquivalence.Separated.CentralTranslation
import Canon.Lemmas.SatakeTheory.Centre.Action
import Canon.Lemmas.SatakeTheory.RankOne.GroundPoint
import Canon.Lemmas.SatakeTheory.Unique.CentralCharacters

/-!
# The centre of a semisimple group is finite

The Lie algebra of the centre of a semisimple group lies in the centre of the Lie algebra, which is
zero.  So the centre is a finite group, and it contains every central point over the field.

## Main results

* `SatakeTheory.MainEquivalence.finite_of_isCentreInclusion`: the centre is finite.
* `SatakeTheory.MainEquivalence.exists_centre`: the centre of a group whose coroots span the
  cocharacters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra WithConv
open scoped TensorProduct MonObj

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k]

variable (k) in
/-- Maps from the unit are maps from the spectrum of the field. -/
theorem exists_comp_toUnit : ∃ s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
    (Spec (.of k)).asOver (Spec (.of k)), ∀ {Y} (z : 𝟙_ _ ⟶ Y), s ≫ toUnit _ ≫ z = z :=
  (RankOne.exists_groundPoint k).imp fun _ h _ z =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) h.1).trans (Category.id_comp z))

variable {H Hz : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hz] [HopfAlgebra k Hz]
  {i : H →ₐc[k] Hz}

/-- The Lie algebra of a central subgroup is central. -/
theorem lie_map_eq_zero (hi : IsCentralPoint (toConv (i : H →ₐ[k] Hz))) (ξ : PointDerivation k Hz)
    (ζ : PointDerivation k H) : ⁅PointDerivation.map i ξ, ζ⁆ = 0 := by
  refine PointDerivation.ext fun a => ?_
  have h := (isCentralPoint_iff_map_comulSkew _).1 hi a
  let f := PointDerivation.toForm k H (PointDerivation.map i ξ)
  let g := PointDerivation.toForm k H ζ
  have key (x : H ⊗[k] H) : LinearMap.mul' k k (TensorProduct.map f g x) =
      LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k Hz ξ) g
        (Algebra.TensorProduct.map (i : H →ₐ[k] Hz) (AlgHom.id k H) x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hc (x : H ⊗[k] H) : LinearMap.mul' k k (TensorProduct.map f g (TensorProduct.comm k H H x)) =
      LinearMap.mul' k k (TensorProduct.map g f x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h' := key (comulSkew a)
  rw [ofConv_toConv] at h
  rw [h, map_zero, map_zero, comulSkew, LinearMap.sub_apply, map_sub, map_sub] at h'
  refine (PointDerivation.toForm_lie _ _ a).trans ?_
  rw [map_zero, LinearMap.zero_apply, ← h']
  exact congrArg _ (hc _).symm

/-- The inclusion of a central subgroup is a central point. -/
theorem isCentralPoint_algHomEquivSpec (hi : IsCentralPoint (toConv (i : H →ₐ[k] Hz))) :
    SchemeTorsor.IsCentralPoint (G := hopfGroup k H) (S := hopfGroup k Hz)
      (algHomEquivSpec (i : H →ₐ[k] Hz)) := fun T t g => by
  let j : hopfGroup k Hz ⟶ hopfGroup k H := algHomEquivSpec (i : H →ₐ[k] Hz)
  have e : (fst (hopfGroup k Hz) (hopfGroup k H) ≫ j) * snd _ _ = snd _ _ * (fst _ _ ≫ j) := by
    refine (cancel_epi (specTensorIso Hz H).hom).1 ?_
    have h := congrArg (fun g => algHomEquivSpec (WithConv.ofConv g))
      (hi (Hz ⊗[k] H) Algebra.TensorProduct.includeLeft (toConv Algebra.TensorProduct.includeRight))
    rw [algHomEquivSpec_mul, algHomEquivSpec_mul] at h
    rw [MonObj.comp_mul, MonObj.comp_mul, specTensorIso_hom_fst_assoc, specTensorIso_hom_snd,
      ← algHomEquivSpec_comp]
    exact h
  have h := lift t g ≫= e
  rwa [MonObj.comp_mul, MonObj.comp_mul, lift_fst_assoc, lift_snd] at h

/-- **Central points over the field are points of the centre.** -/
theorem exists_comp_eq_of_isCentralPoint (hi : IsCentreInclusion i)
    {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k H}
    (hz : SchemeTorsor.IsCentralPoint z) :
    ∃ w : 𝟙_ _ ⟶ hopfGroup k Hz, w ≫ algHomEquivSpec (i : H →ₐ[k] Hz) = z := by
  obtain ⟨s, hs⟩ := exists_comp_toUnit k
  obtain ⟨χ, hχ⟩ := (algHomEquivSpec (A := H) (T := k)).surjective (toUnit _ ≫ z)
  have h : IsCentralPoint (toConv χ) := fun S _ _ φ g => by
    have e := hz (algHomEquivSpec φ ≫ toUnit ((Spec (.of k)).asOver _)) (algHomEquivSpec g.ofConv)
    rw [Category.assoc, ← hχ, ← algHomEquivSpec_comp] at e
    exact ofConv_injective (algHomEquivSpec.injective
      ((algHomEquivSpec_mul _ _).trans (e.trans (algHomEquivSpec_mul _ _).symm)))
  have hk : RingHom.ker (i : H →ₐ[k] Hz).toRingHom ≤ RingHom.ker χ.toRingHom :=
    fun a ha => (hi.2.2 k χ).2 h a ha
  refine ⟨s ≫ algHomEquivSpec (AlgHom.liftOfSurjective (i : H →ₐ[k] Hz) hi.1 χ hk), ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) ?_).trans (hs z))
  exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg _
    (AlgHom.liftOfSurjective_comp (i : H →ₐ[k] Hz) hi.1 χ hk)).trans hχ)

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The centre of a semisimple group is finite.** -/
theorem finite_of_isCentreInclusion (hH : IsReductive k H)
    [LieAlgebra.IsKilling k (PointDerivation k H)] {Hz : Type u} [CommRing Hz] [HopfAlgebra k Hz]
    {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i) : Module.Finite k Hz := by
  obtain ⟨J, _, _, n, e, -⟩ := exists_centralCharacters hH hi
  let φ : H →ₐc[k] AddMonoidAlgebra k (∀ j, ZMod (n j)) := (e.symm : Hz →ₐc[k] _).comp i
  have hφ : Function.Surjective φ := e.symm.surjective.comp hi.1
  have hc : IsCentralPoint (toConv (φ : H →ₐ[k] AddMonoidAlgebra k (∀ j, ZMod (n j)))) :=
    (hi.2.2 _ _).1 fun a ha => (congrArg e.symm ha).trans (map_zero _)
  have hl (l : (∀ j, ZMod (n j)) →+ k) : l = 0 := by
    refine torusLieHom_injective φ hφ (Eq.trans ?_ (map_zero _).symm)
    obtain ⟨ξ, hξ⟩ := (range_torusLieHom φ).le ⟨l, rfl⟩
    have h : torusLieHom φ l ∈ LieAlgebra.center k (PointDerivation k H) := by
      rw [← hξ]
      refine (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun ζ => ?_
      rw [← lie_skew]
      exact neg_eq_zero.2 (lie_map_eq_zero hc ξ ζ)
    rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at h
  have hn (j) : NeZero (n j) := ⟨fun hj => by
    let a : ZMod (n j) →+ k := (Int.castAddHom k).comp
      (ZMod.ringEquivCongr hj : ZMod (n j) ≃+* ℤ).toAddMonoidHom
    have h : a 1 = 1 := (congrArg (Int.castAddHom k) (map_one (ZMod.ringEquivCongr hj))).trans
      Int.cast_one
    have h₀ := DFunLike.congr_fun (hl (a.comp (Pi.evalAddMonoidHom _ j))) (Pi.single j 1)
    exact one_ne_zero (h.symm.trans ((congrArg a (Pi.single_eq_same j 1)).symm.trans h₀))⟩
  exact Module.Finite.equiv (e : AddMonoidAlgebra k (∀ j, ZMod (n j)) ≃ₗ[k] Hz)

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}

/-- **The centre of a simply connected group** is a finite group that contains all central
points. -/
theorem exists_centre (hG : HopfAlgebra.IsReductive k H)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) :
    ∃ (F : Over (Spec (CommRingCat.of k))) (_ : GrpObj F) (j : F ⟶ hopfGroup k H) (_ : IsMonHom j),
      SchemeTorsor.IsCentralPoint j ∧ Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) ∧
        ∀ z : 𝟙_ _ ⟶ hopfGroup k H, SchemeTorsor.IsCentralPoint z → ∃ w : 𝟙_ _ ⟶ F, w ≫ j = z := by
  have : LieAlgebra.IsKilling k (PointDerivation k H) :=
    _root_.MainEquivalence.isKilling_of_forall_positiveCoroots hG P fun x hx =>
      (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun l =>
        AddSubgroup.closure_induction (p := fun c _ => c x = 0) hx rfl
          (fun a b _ _ ha hb => by simp [ha, hb]) (fun a _ ha => by simp [ha])
          (hP ▸ AddSubgroup.mem_top l.toAddMonoidHom)
  obtain ⟨Hz, _, _, i, hi⟩ := exists_isCentreInclusion k H
  have := finite_of_isCentreInclusion hG hi
  refine ⟨hopfGroup k Hz, inferInstance, algHomEquivSpec (i : H →ₐ[k] Hz),
    BorelTorus.isMonHom_algHomEquivSpec i,
    isCentralPoint_algHomEquivSpec ((hi.2.2 _ _).1 fun _ h => h),
    .of_injective (fun z => (algHomEquivSpec (A := Hz) (T := k)).symm (toUnit _ ≫ z))
      fun z z' h => ?_,
    fun _ hz => exists_comp_eq_of_isCentralPoint hi hz⟩
  obtain ⟨s, hs⟩ := exists_comp_toUnit k
  exact (hs z).symm.trans ((s ≫= algHomEquivSpec.symm.injective h).trans (hs z'))

end SatakeTheory.MainEquivalence

end
