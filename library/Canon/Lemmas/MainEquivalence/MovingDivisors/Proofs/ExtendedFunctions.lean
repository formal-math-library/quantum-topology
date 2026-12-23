import Canon.Lemmas.MainEquivalence.MovingDivisors.PartOffZeros
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DensePart
import Canon.Lemmas.MainEquivalence.Zeros.DivisibleFunctions
import Canon.Lemmas.MainEquivalence.Zeros.InvertedFunctions

/-!
# Functions off the zeros of a section that extend

Let `s` be a section of a line on a family of smooth projective curves with finitely many zeros on
each fibre, and `T` a torsor on the family. The changes of the affine base after which a function on
`T` off the zeros of `s` extends are those that kill finitely many functions on the base.

On the pairs of a point of `T` and a frame of the line the section is a function `σ`, the function
is a quotient by a power of `σ`, and it extends if this power divides the numerator.

## Main results

* `MainEquivalence.SectionOfLine.mono_partMap`
* `MainEquivalence.SectionOfLine.HasDegree.exists_finset_extends`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

/-- Powers of an ideal with regular equations are not zero. -/
theorem HasRegularEquations.pow_ne_bot {Y : Scheme.{u}} [Nonempty Y] {I : Y.IdealSheafData}
    (hI : HasRegularEquations I) (n : ℕ) : I ^ n ≠ ⊥ := by
  induction n with
  | zero =>
    intro h
    obtain ⟨z⟩ := (inferInstance : Nonempty Y)
    exact ((congrArg Scheme.IdealSheafData.support h).ge (show z ∈ _ from trivial)).elim
  | succ n ih =>
    exact fun h => ih (le_bot_iff.1 (hI.le_of_mul_le
      (by rw [← pow_succ', h, Scheme.IdealSheafData.mul_bot])))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} (s : SectionOfLine ℓ)
  {A : CommAlgCat.{u} k} (f : S ⟶ A)

/-- The part where a section has no zeros is a part of the product, after all changes of the
base. -/
theorem SectionOfLine.mono_partMap : Mono (s.partMap f) := by
  refine ⟨fun {T} a b h => ?_⟩
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _) h
  simp only [familyPullbackToCurve, Category.assoc, lift_fst, lift_snd] at h₁ h₂
  have := s.mono_lift_part
  refine familyPullback_hom_ext ((cancel_mono (lift s.partToCurve s.partToBase)).1 ?_) h₂
  rw [comp_lift, comp_lift, Category.assoc, Category.assoc, h₁, Category.assoc, Category.assoc,
    Limits.pullback.condition, reassoc_of% h₂]

variable {Γ : Over (Spec (CommRingCat.of k))} [GrpObj Γ] [IsAffineHom Γ.hom]
  (T : SchemeTorsor Γ (X ⊗ (algSpec (.of k)).obj (op A)))
  (h : (T.pullback (s.partMap f)).tot ⟶ lineMonoid k)

/-- A function off the zeros of a section is the quotient of a function on the pairs of a point of
the torsor and a frame of the line by a power of the section. -/
theorem SectionOfLine.exists_quotient [IsProper X.hom] :
    let L := ℓ.pullback (X ◁ (algSpec (.of k)).map f.op)
    ∃ (n : ℕ) (b w : (T.prod L).tot ⟶ lineMonoid k),
      coordinateOfMap b = coordinateOfMap (T.prodSnd L ≫ (s.pullback _).toFun) ^ n ∧
        ∀ {W : Over (Spec (CommRingCat.of k))} (z : W ⟶ (T.prod L).tot)
          (y : W ⟶ (T.pullback (s.partMap f)).tot), z ≫ T.prodFst L = y ≫ T.pullbackFst _ →
            z ≫ w = (z ≫ b) * (y ≫ h) ∧ ∃ u, z ≫ b = u ≫ lineUnitsInclusion k := by
  intro L
  have : IsAffineHom (lineUnits k).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom (Γ ⊗ lineUnits k).hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.fst Γ.hom (lineUnits k).hom ≫ Γ.hom))
  have := (T.prod L).isAffineHom_proj
  have : IsProper (snd X ((algSpec (.of k)).obj (op A))).left := by
    rw [Over.snd_left]
    infer_instance
  let q : (X ⊗ (algSpec (.of k)).obj (op A)).left ⟶ Spec (.of A) := (snd X _).left
  have : IsProper q := this
  have := (quasiCompact_iff_compactSpace (f := (T.prod L).proj.left ≫ q)).1 inferInstance
  have := (quasiSeparated_iff_quasiSeparatedSpace ((T.prod L).proj.left ≫ q)).1 inferInstance
  let σ := T.prodSnd L ≫ (s.pullback _).toFun
  let e := MapOver.ofPullback ℓ (X ◁ (algSpec (.of k)).map f.op)
  obtain ⟨u, hu⟩ := exists_openInclusion_comp_eq σ
  obtain ⟨a, ha⟩ := SectionOfLine.exists_partMap_eq e rfl (s' := s.pullback _)
    ((Category.assoc _ _ _).trans hu)
  let y₀ := (T.isPullback_pullbackFst (s.partMap f)).lift (openInclusion _ ≫ T.prodFst L) a (by
    rw [ha, Category.assoc, Category.assoc, (T.isPullback_prodFst L).w])
  obtain ⟨n, b, w, hb, hw⟩ := exists_openInclusion_comp_eq_mul σ (y₀ ≫ h)
  refine ⟨n, b, w, hb, fun {W} z y hzy => ?_⟩
  obtain ⟨v, hv⟩ := SectionOfLine.exists_units_partMap e rfl (s' := s.pullback _)
  let l := (L.isPullback_pullbackFst (s.partMap f)).lift (z ≫ T.prodSnd L)
    (y ≫ (T.pullback (s.partMap f)).proj) (by
      rw [Category.assoc, ← (T.isPullback_prodFst L).w, reassoc_of% hzy, T.pullbackFst_proj,
        Category.assoc])
  have hl : l ≫ L.pullbackFst _ = z ≫ T.prodSnd L := IsPullback.lift_fst _ _ _ _
  have hz : z ≫ σ = (l ≫ v) ≫ lineUnitsInclusion k := by
    rw [Category.assoc, ← hv, reassoc_of% hl]
  refine ⟨?_, exists_units_of_coordinateOfMap_eq_pow hb hz⟩
  obtain ⟨z, rfl⟩ := exists_lift_basicOpen hz
  have := s.mono_partMap f
  have : Mono (T.pullbackFst (s.partMap f)) := inferInstanceAs (Mono (Limits.pullback.fst _ _))
  have hy : z ≫ y₀ = y := by
    rw [← cancel_mono (T.pullbackFst (s.partMap f)), ← hzy, Category.assoc, IsPullback.lift_fst,
      Category.assoc]
  rw [Category.assoc, hw, MonObj.comp_mul, reassoc_of% hy, Category.assoc]

variable {s} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {m : ℕ} (hs : s.HasDegree m)

include hs

/-- **A function off the zeros of a section extends** after a change of the base exactly if it kills
finitely many functions on the base. -/
theorem SectionOfLine.HasDegree.exists_finset_extends :
    ∃ t : Finset A, ∀ {A' : CommAlgCat.{u} k} (φ : A ⟶ A'),
      (∃ h' : (T.pullback (X ◁ (algSpec (.of k)).map φ.op)).tot ⟶ lineMonoid k,
        ∀ {W : Over (Spec (CommRingCat.of k))} (x : W ⟶ _) (y : W ⟶ _),
          x ≫ T.pullbackFst (X ◁ (algSpec (.of k)).map φ.op) = y ≫ T.pullbackFst (s.partMap f) →
            x ≫ h' = y ≫ h) ↔ ∀ a ∈ t, φ a = 0 := by
  let L := ℓ.pullback (X ◁ (algSpec (.of k)).map f.op)
  let P := T.prod L
  let s' : SectionOfLine L := s.pullback _
  obtain ⟨n, b, w, hb, hw⟩ := s.exists_quotient f T h
  obtain ⟨J, hJ, hJ'⟩ := s'.exists_ideal
  have hP : (J ^ n).comap P.proj.left = (lineZero k).comap b.left := by
    have h₁ : J.comap P.proj.left = (lineZero k).comap (T.prodSnd L ≫ s'.toFun).left := by
      rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, ← hJ',
        ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, ← (T.isPullback_prodFst L).w]
      rfl
    rw [Scheme.IdealSheafData.comap_pow, h₁]
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, ideal_comap_lineZero, ideal_comap_lineZero,
      hb, map_pow, Ideal.span_singleton_pow]
  have hJ₁ : IsLocallyPrincipal (J ^ n) := fun z => by
    obtain ⟨U, hU, e, he⟩ := hJ z
    refine ⟨U, hU, e ^ n, ?_⟩
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, he]
    exact Ideal.span_singleton_pow e n
  have hJ₂ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ (algSpec (.of k)).obj (op A)) :
      (J ^ n).comap (X ◁ y).left ≠ ⊥ := by
    have := (isIntegral_tensor_field X K).nonempty
    obtain ⟨x, hx⟩ := hs.of_mapOver (MapOver.ofPullback ℓ _) rfl (s' := s') K y
    rw [Scheme.IdealSheafData.comap_pow, (hasZeros_pullback_iff hJ').1 hx]
    exact HasRegularEquations.pow_ne_bot (Y := (X ⊗ (algSpec (.of k)).obj (op (.of k K))).left)
      (hasRegularEquations_graphsIdeal_family x) n
  have : IsAffineHom (Γ ⊗ lineUnits k).hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.fst Γ.hom (lineUnits k).hom ≫ Γ.hom))
  obtain ⟨t, ht⟩ := exists_finset_exists_mul_eq P hJ₁ hJ₂ b w hP
  refine ⟨t, fun {A'} φ => Iff.trans ?_ (ht φ)⟩
  let g := X ◁ (algSpec (.of k)).map φ.op
  let T' := T.pullback g
  let P' := P.pullback g
  -- points of the torsor over the part
  have hT {W : Over (Spec (CommRingCat.of k))} (z : W ⟶ T.tot)
      (x : W ⟶ familyPullback s.partToBase (f ≫ φ))
      (hz : z ≫ T.proj = x ≫ s.partMap (f ≫ φ) ≫ g) : ∃ y, y ≫ T.pullbackFst (s.partMap f) = z :=
    ⟨(T.isPullback_pullbackFst _).lift z (x ≫ familyPullbackMap s.partToBase φ rfl) (by
      rw [hz, Category.assoc, familyPullbackMap_toCurve]), IsPullback.lift_fst _ _ _ _⟩
  have := P'.flat
  have := T'.flat
  refine ⟨fun ⟨h', hh⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · let q : P'.tot ⟶ T'.tot := (T.isPullback_pullbackFst g).lift (P.pullbackFst g ≫ T.prodFst L)
      P'.proj (by rw [Category.assoc, ← T.prod_proj, P.pullbackFst_proj])
    have hq : q ≫ T.pullbackFst g = P.pullbackFst g ≫ T.prodFst L := IsPullback.lift_fst _ _ _ _
    refine ⟨q ≫ h', hs.hom_ext (f ≫ φ) (q := P'.proj) fun {V} z x hzx => ?_⟩
    obtain ⟨y, hy⟩ := hT (z ≫ P.pullbackFst g ≫ T.prodFst L) x (by
      rw [Category.assoc, Category.assoc, ← T.prod_proj, P.pullbackFst_proj, reassoc_of% hzx])
    have h₁ := (hw (z ≫ P.pullbackFst g) y ((Category.assoc _ _ _).trans hy.symm)).1
    have h₂ := hh (z ≫ q) y (by rw [Category.assoc, hq, hy])
    rw [Category.assoc, Category.assoc] at h₁
    rw [Category.assoc] at h₂
    rw [MonObj.comp_mul, h₁, h₂, mul_comm]
  · -- the frames of the line over the points of the torsor
    let K := L.pullback (T'.proj ≫ g)
    have hK : K.proj ≫ T'.proj ≫ g = (K.proj ≫ T.pullbackFst g) ≫ T.proj := by
      rw [Category.assoc, T.pullbackFst_proj]
    let a : K.tot ⟶ P.tot := (T.isPullback_prodFst L).lift (K.proj ≫ T.pullbackFst g)
      (L.pullbackFst _) (hK.symm.trans (L.pullbackFst_proj _).symm)
    have ha : a ≫ T.prodFst L = K.proj ≫ T.pullbackFst g := IsPullback.lift_fst _ _ _ _
    let q : K.tot ⟶ P'.tot := (P.isPullback_pullbackFst g).lift a (K.proj ≫ T'.proj) (by
      rw [T.prod_proj, reassoc_of% ha, ← Category.assoc, ← hK, Category.assoc])
    have hq : q ≫ P.pullbackFst g = a := IsPullback.lift_fst _ _ _ _
    have key {W : Over (Spec (CommRingCat.of k))} (z : W ⟶ K.tot)
        (y : W ⟶ (T.pullback (s.partMap f)).tot)
        (hy : z ≫ K.proj ≫ T.pullbackFst g = y ≫ T.pullbackFst _) : z ≫ q ≫ c = y ≫ h := by
      obtain ⟨h₁, u, hu⟩ := hw (z ≫ a) y (by rw [Category.assoc, ha, hy])
      refine eq_of_mul_lineUnitsInclusion u ?_
      have h₂ := z ≫= q ≫= hc
      rw [MonObj.comp_mul, MonObj.comp_mul, reassoc_of% hq, reassoc_of% hq, ← Category.assoc z a,
        ← Category.assoc z a, h₁, hu] at h₂
      exact h₂.trans (mul_comm _ _)
    have := K.flat
    have : Flat (lineUnits k).hom :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Flat (fst K.tot (lineUnits k)).left := by
      rw [Over.fst_left]
      infer_instance
    have : Flat (fst K.tot (lineUnits k) ≫ K.proj ≫ T'.proj).left :=
      inferInstanceAs (Flat (_ ≫ _ ≫ _))
    obtain ⟨h', hh', -⟩ := K.existsUnique_desc (q ≫ c) <|
      hs.hom_ext (f ≫ φ) (q := fst K.tot (lineUnits k) ≫ K.proj ≫ T'.proj) fun {V} z x hzx => by
        obtain ⟨y, hy⟩ := hT (z ≫ fst _ _ ≫ K.proj ≫ T.pullbackFst g) x (by
          have h₁ := hzx =≫ g
          simp only [Category.assoc] at h₁ ⊢
          rw [T.pullbackFst_proj, h₁])
        have h₁ := key (z ≫ K.act) y (by rw [Category.assoc, reassoc_of% K.act_proj, hy])
        have h₂ := key (z ≫ fst _ _) y (by rw [Category.assoc, hy])
        simpa using h₁.trans h₂.symm
    refine ⟨h', fun {W} x y hxy => (K.pullback x).cancel_proj ?_⟩
    have h₁ := key (K.pullbackFst x) ((K.pullback x).proj ≫ y) (by
      rw [K.pullbackFst_proj_assoc, hxy, Category.assoc])
    rw [← hh', K.pullbackFst_proj_assoc, Category.assoc] at h₁
    exact h₁

end MainEquivalence

end
