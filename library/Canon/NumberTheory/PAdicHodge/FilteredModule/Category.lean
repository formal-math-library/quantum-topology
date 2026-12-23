import Canon.NumberTheory.PAdicHodge.Sen.CRepresentation
import Canon.NumberTheory.PAdicHodge.FilteredModule
import Mathlib.RingTheory.FilteredAlgebra.Basic

open CategoryTheory DirectSum TensorProduct

noncomputable section

universe u v

/-- A filtered ring: a ring `R` with a decreasing, exhaustive, separated filtration `(R_i)_{i ∈ ℤ}`
by additive subgroups with `1 ∈ R_0` and `R_i R_j ⊆ R_{i+j}`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-ring. -/
structure FilteredRing (R : Type u) [Ring R] where
  /-- The filtration `R_i`. -/
  fil : ℤ → AddSubgroup R
  /-- Decreasing, `1 ∈ R_0`, `R_i R_j ⊆ R_{i+j}` (a ring filtration indexed by `ℤᵒᵈ`). -/
  isRingFiltration : IsRingFiltration (fun i : ℤᵒᵈ => fil i.ofDual) (fun i => fil (i.ofDual + 1))
  /-- Exhaustive: `⋃ R_i = R`. -/
  exhaustive : ⨆ i, fil i = ⊤
  /-- Separated: `⋂ R_i = 0`. -/
  separated : ⨅ i, fil i = ⊥

/-- A filtered `k`-algebra: a `k`-algebra `A` with a filtered-ring structure whose pieces `A_i` are
`k`-submodules.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-algebra. -/
structure FilteredAlgebra (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] where
  /-- The filtration `A_i` by `k`-submodules. -/
  fil : ℤ → Submodule k A
  /-- Decreasing, `1 ∈ A_0`, `A_i A_j ⊆ A_{i+j}` (a ring filtration indexed by `ℤᵒᵈ`). -/
  isRingFiltration : IsRingFiltration (fun i : ℤᵒᵈ => fil i.ofDual) (fun i => fil (i.ofDual + 1))
  /-- Exhaustive: `⋃ A_i = A`. -/
  exhaustive : ⨆ i, fil i = ⊤
  /-- Separated: `⋂ A_i = 0`. -/
  separated : ⨅ i, fil i = ⊥

namespace Submodule

/-- The product `gr^i × gr^j → gr^{i+j}`, `(a, b) ↦ ab` mod `Fil^{i+j+1}`, of a multiplicative
filtration of a `k`-algebra (`gr^i = Fil^i / Fil^{i+1}`); the product of `FilteredRing.gr` and
`FilteredAlgebra.gr`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-algebra. -/
def gradedMul {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (F : ℤ → Submodule k A)
    (hF : ∀ {i j : ℤ} {a b : A}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) (i j : ℤ) :
    (↥(F i) ⧸ (F (i + 1)).comap (F i).subtype) →ₗ[k]
      (↥(F j) ⧸ (F (j + 1)).comap (F j).subtype) →ₗ[k]
        ↥(F (i + j)) ⧸ (F (i + j + 1)).comap (F (i + j)).subtype :=
  liftQ _ (LinearMap.flip <| liftQ _ (LinearMap.flip <| LinearMap.mk₂ k
      (fun (a : F i) (b : F j) =>
        Quotient.mk (p := (F (i + j + 1)).comap (F (i + j)).subtype) ⟨a * b, hF a.2 b.2⟩)
      (fun a a' b => by rw [← Quotient.mk_add]; exact congrArg _ (Subtype.ext (add_mul ..)))
      (fun c a b => by rw [← Quotient.mk_smul]; exact congrArg _ (Subtype.ext (smul_mul_assoc ..)))
      (fun a b b' => by rw [← Quotient.mk_add]; exact congrArg _ (Subtype.ext (mul_add ..)))
      (fun c a b => by rw [← Quotient.mk_smul]; exact congrArg _ (Subtype.ext (mul_smul_comm ..))))
    fun b (hb : b.1 ∈ F (j + 1)) => LinearMap.mem_ker.2 <| LinearMap.ext fun a =>
      (Quotient.mk_eq_zero _).2 (by show _ ∈ F (i + j + 1); rw [add_assoc]; exact hF a.2 hb))
    fun a (ha : a.1 ∈ F (i + 1)) => LinearMap.mem_ker.2 <| linearMap_qext _ <|
      LinearMap.ext fun b => (Quotient.mk_eq_zero _).2
        (by show _ ∈ F (i + j + 1); rw [add_right_comm]; exact hF ha b.2)

/-- Classes `[a] ∈ gr^i` and `[b] ∈ gr^j` (`gr^i = Fil^i / Fil^{i+1}`) are equal in the graded
monoid `Σ_i gr^i` when `i = j` and `a = b` (transport of `GradedMonoid.mk` along `i = j`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-ring. -/
theorem gradedMonoid_mk_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (F : ℤ → Submodule k A) {i j : ℤ} (h : i = j) {a b : A} (hab : a = b) (ha : a ∈ F i)
    (hb : b ∈ F j) :
    GradedMonoid.mk (A := fun i => ↥(F i) ⧸ (F (i + 1)).comap (F i).subtype) i
      (Quotient.mk ⟨a, ha⟩) = GradedMonoid.mk j (Quotient.mk ⟨b, hb⟩) := by
  subst h hab; rfl

/-- The graded-ring structure on `gr^• = ⊕_i Fil^i / Fil^{i+1}` of a multiplicative filtration
with `1 ∈ Fil^0`: the unit is the class of `1` in `gr^0` and the product is `gradedMul`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-ring. -/
@[instance_reducible]
def gradedGRing {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (F : ℤ → Submodule k A)
    (hF : ∀ {i j : ℤ} {a b : A}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) (h1 : (1 : A) ∈ F 0) :
    DirectSum.GRing fun i => ↥(F i) ⧸ (F (i + 1)).comap (F i).subtype :=
  letI : GradedMonoid.GOne fun i => ↥(F i) ⧸ (F (i + 1)).comap (F i).subtype :=
    ⟨Quotient.mk ⟨1, h1⟩⟩
  letI : GradedMonoid.GMul fun i => ↥(F i) ⧸ (F (i + 1)).comap (F i).subtype :=
    ⟨fun a b => gradedMul F hF _ _ a b⟩
  { one := Quotient.mk ⟨1, h1⟩
    mul a b := gradedMul F hF _ _ a b
    mul_zero _ := map_zero _
    zero_mul _ := by rw [map_zero, LinearMap.zero_apply]
    mul_add _ _ _ := map_add _ _ _
    add_mul _ _ _ := by rw [map_add, LinearMap.add_apply]
    one_mul := by
      rintro ⟨i, a⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.mk_surjective _ a
      refine gradedMonoid_mk_eq F (zero_add i) ?_ _ _
      simp only [one_mul]
    mul_one := by
      rintro ⟨i, a⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.mk_surjective _ a
      refine gradedMonoid_mk_eq F (add_zero i) ?_ _ _
      simp only [mul_one]
    mul_assoc := by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.mk_surjective _ a
      obtain ⟨⟨b, hb⟩, rfl⟩ := Quotient.mk_surjective _ b
      obtain ⟨⟨c, hc⟩, rfl⟩ := Quotient.mk_surjective _ c
      exact gradedMonoid_mk_eq F (add_assoc i j l) (by simp only [mul_assoc]) _ _
    natCast n := n • Quotient.mk ⟨1, h1⟩
    natCast_zero := zero_smul _ _
    natCast_succ n := succ_nsmul _ n
    intCast n := n • Quotient.mk ⟨1, h1⟩
    intCast_ofNat n := natCast_zsmul _ n
    intCast_negSucc_ofNat n := negSucc_zsmul _ n }

end Submodule

/-- The associated graded ring `gr^•(R) = ⊕_i R_i / R_{i+1}`, a ring by
`FilteredRing.instGRing` (unit `[1] ∈ gr^0`, product `Submodule.gradedMul`). The sum is taken over
the additive groups `R_i / R_{i+1}` (`AddCommGroup.toAddCommMonoid`, the instance `DirectSum.ring`
is stated over), so that the ring's `+`, `-` and `*` are the ones found on `gr^•(R)` and its
distributive and negation laws apply to them.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-ring. -/
abbrev FilteredRing.gr {R : Type u} [Ring R] (𝓡 : FilteredRing R) : Type u :=
  @DirectSum ℤ (fun i => ↥(𝓡.fil i).toIntSubmodule ⧸
    (𝓡.fil (i + 1)).toIntSubmodule.comap (𝓡.fil i).toIntSubmodule.subtype)
    fun _ => AddCommGroup.toAddCommMonoid

/-- The graded-ring structure of `gr^•(R)`: unit the class of `1` in `gr^0`, product
`Submodule.gradedMul` of `R_i R_j ⊆ R_{i+j}`; it makes `FilteredRing.gr` a ring.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-ring. -/
instance FilteredRing.instGRing {R : Type u} [Ring R] (𝓡 : FilteredRing R) :
    DirectSum.GRing fun i => ↥(𝓡.fil i).toIntSubmodule ⧸
      (𝓡.fil (i + 1)).toIntSubmodule.comap (𝓡.fil i).toIntSubmodule.subtype :=
  Submodule.gradedGRing (fun i => (𝓡.fil i).toIntSubmodule)
    (fun ha hb => 𝓡.isRingFiltration.mul_mem (i := .toDual _) (j := .toDual _) ha hb)
    𝓡.isRingFiltration.one_mem

/-- The associated graded `k`-algebra `gr^•(A) = ⊕_i A_i / A_{i+1}`, a ring by
`FilteredAlgebra.instGRing` and a `k`-algebra by `FilteredAlgebra.instGAlgebra` (product
`Submodule.gradedMul`). The sum is taken over the additive groups `A_i / A_{i+1}`, so that
`AddCommGroup`, `Ring` and `Algebra k` are all found on it.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-algebra. -/
abbrev FilteredAlgebra.gr {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (𝒜 : FilteredAlgebra k A) : Type v :=
  @DirectSum ℤ (fun i => ↥(𝒜.fil i) ⧸ (𝒜.fil (i + 1)).comap (𝒜.fil i).subtype)
    fun _ => AddCommGroup.toAddCommMonoid

/-- The graded-ring structure of `gr^•(A)`: unit the class of `1` in `gr^0`, product
`Submodule.gradedMul` of `A_i A_j ⊆ A_{i+j}`; it makes `FilteredAlgebra.gr` a ring.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-algebra. -/
instance FilteredAlgebra.instGRing {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Algebra k A] (𝒜 : FilteredAlgebra k A) :
    DirectSum.GRing fun i => ↥(𝒜.fil i) ⧸ (𝒜.fil (i + 1)).comap (𝒜.fil i).subtype :=
  Submodule.gradedGRing 𝒜.fil
    (fun ha hb => 𝒜.isRingFiltration.mul_mem (i := .toDual _) (j := .toDual _) ha hb)
    𝒜.isRingFiltration.one_mem

/-- The graded `k`-algebra structure of `gr^•(A)`: `k → gr^0`, `r ↦ r · [1]`; it makes
`FilteredAlgebra.gr` a `k`-algebra.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 4.1.1 (p. 45).
Catalogue: nt-def-filtered-algebra. -/
instance FilteredAlgebra.instGAlgebra {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Algebra k A] (𝒜 : FilteredAlgebra k A) :
    @DirectSum.GAlgebra ℤ k (fun i => ↥(𝒜.fil i) ⧸ (𝒜.fil (i + 1)).comap (𝒜.fil i).subtype) _
      (fun _ => AddCommGroup.toAddCommMonoid) _ _ _ where
  toFun :=
    { toFun r := Submodule.Quotient.mk ⟨r • 1, (𝒜.fil 0).smul_mem r 𝒜.isRingFiltration.one_mem⟩
      map_zero' := (Submodule.Quotient.mk_eq_zero _).2 (by
        simp only [zero_add, zero_smul, Submodule.mem_comap, Submodule.subtype_apply, zero_mem])
      map_add' r s := by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (add_smul r s 1)) }
  map_one := congrArg _ (Subtype.ext (one_smul k 1))
  map_mul r s := Submodule.gradedMonoid_mk_eq 𝒜.fil (add_zero 0).symm
    (by simp only [Algebra.mul_smul_comm, mul_one, smul_smul, mul_comm]) _ _
  commutes r := by
    rintro ⟨i, x⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact Submodule.gradedMonoid_mk_eq 𝒜.fil (add_comm 0 i)
      (by simp only [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]) _ _
  smul_def r := by
    rintro ⟨i, x⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact Submodule.gradedMonoid_mk_eq 𝒜.fil (zero_add i).symm (a := r • x)
      (by simp only [Algebra.smul_mul_assoc, one_mul]) _ _

/-- `Fil_F`: finite-dimensional `F`-vector spaces with a decreasing, exhaustive, separated
`ℤ`-filtration (the full subcategory of `FilteredVectCat F` on finite-dimensional objects).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 6.2.2 (p. 74).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 99, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98–99, prose.
Catalogue: nt-def-tensor-product-and-dual-in-fil-f. -/
abbrev FDFilteredVectCat (F : Type u) [Field F] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun D : FilteredVectCat F => FiniteDimensional F D

namespace FDFilteredVectCat

variable {F : Type u} [Field F]

variable (F) in
/-- The unit object `F[0]`: `F` with `Fil^i = F` for `i ≤ 0` and `Fil^i = 0` for `i > 0`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 6.2.2 (p. 74).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 99, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98–99, prose.
Catalogue: nt-def-tensor-product-and-dual-in-fil-f. -/
def unit : FDFilteredVectCat F where
  obj :=
    { carrier := F
      fil := FilteredPhiNModule.unitFil
      antitone i j h := by
        unfold FilteredPhiNModule.unitFil
        split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (h.trans h₁) h₂
      exhaustive := eq_top_iff.2 (le_iSup_of_le 0 (if_pos le_rfl).ge)
      separated := eq_bot_iff.2 (iInf_le_of_le 1 (if_neg (by omega)).le) }
  property := Module.Finite.self F

/-- The tensor product `D ⊗ D'`: `D ⊗_F D'` with `Fil^n = Σ_{p+q=n} Fil^p D ⊗_F Fil^q D'`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 6.2.2 (p. 74).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 99, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98–99, prose.
Catalogue: nt-def-tensor-product-and-dual-in-fil-f. -/
def tensor (D D' : FDFilteredVectCat F) : FDFilteredVectCat F :=
  have top (E : FDFilteredVectCat F) : ∃ a, E.obj.fil a = ⊤ := by
    have : FiniteDimensional F E.obj := E.2
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := wellFounded_gt.has_min (Set.range E.obj.fil) ⟨_, 0, rfl⟩
    exact ⟨a, eq_top_iff.2 <| E.obj.exhaustive.ge.trans <| iSup_le fun i => (E.obj.antitone
      (min_le_right a i)).trans ((E.obj.antitone (min_le_left a i)).eq_of_not_lt
        (ha _ ⟨_, rfl⟩)).ge⟩
  have bot (E : FDFilteredVectCat F) : ∃ b, E.obj.fil b = ⊥ := by
    have : FiniteDimensional F E.obj := E.2
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := wellFounded_lt.has_min (Set.range E.obj.fil) ⟨_, 0, rfl⟩
    exact ⟨b, eq_bot_iff.2 <| (le_iInf fun i => ((E.obj.antitone (le_max_left b i)).eq_of_not_lt
      (hb _ ⟨_, rfl⟩)).ge.trans (E.obj.antitone (le_max_right b i))).trans E.obj.separated.le⟩
  { obj :=
    { carrier := D.obj ⊗[F] D'.obj
      fil := FilteredPhiNModule.tensorFil D.obj.fil D'.obj.fil
      antitone _ _ h := iSup_mono fun _ =>
        Submodule.map₂_le_map₂ le_rfl (D'.obj.antitone (by omega))
      exhaustive := by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro (top D) (top D')
        exact eq_top_iff.2 <| le_iSup_of_le (a + b) <| le_iSup_of_le a <| by
          rw [add_sub_cancel_left, ha, hb, map₂_mk_top_top_eq_top]
      separated := by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro (bot D) (bot D')
        refine eq_bot_iff.2 (iInf_le_of_le (a + b) (iSup_le fun c => ?_))
        rcases le_or_gt a c with hc | hc
        · rw [eq_bot_iff.2 ((D.obj.antitone hc).trans ha.le), Submodule.map₂_bot_left]
        · rw [eq_bot_iff.2 ((D'.obj.antitone (by omega : b ≤ a + b - c)).trans hb.le),
            Submodule.map₂_bot_right] }
    property := by
      have : FiniteDimensional F D.obj := D.2
      have : FiniteDimensional F D'.obj := D'.2
      infer_instance }

/-- The dual `D^∨`: `Hom_F(D, F)` with `Fil^i D^∨ = (Fil^{1-i} D)^⊥`, so that `F[0]^∨ = F[0]`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 6.2.2 (p. 74).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 99, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98–99, prose.
Catalogue: nt-def-tensor-product-and-dual-in-fil-f. -/
def dual (D : FDFilteredVectCat F) : FDFilteredVectCat F where
  obj :=
    { carrier := Module.Dual F D.obj
      fil i := (D.obj.fil (1 - i)).dualAnnihilator
      antitone _ _ h := Submodule.dualAnnihilator_anti (D.obj.antitone (by omega))
      exhaustive := by
        have : FiniteDimensional F D.obj := D.2
        obtain ⟨_, ⟨b, rfl⟩, hb⟩ := wellFounded_lt.has_min (Set.range D.obj.fil) ⟨_, 0, rfl⟩
        have hb : D.obj.fil b = ⊥ := eq_bot_iff.2 <| (le_iInf fun i => ((D.obj.antitone
          (le_max_left b i)).eq_of_not_lt (hb _ ⟨_, rfl⟩)).ge.trans
          (D.obj.antitone (le_max_right b i))).trans D.obj.separated.le
        refine eq_top_iff.2 (le_iSup_of_le (1 - b) ?_)
        rw [sub_sub_cancel, hb, Submodule.dualAnnihilator_bot]
      separated := by
        rw [← Submodule.dualAnnihilator_iSup_eq, ← Submodule.dualAnnihilator_top]
        exact congrArg _ (eq_top_iff.2 <| D.obj.exhaustive.ge.trans <| iSup_le fun i =>
          le_iSup_of_le (1 - i) (congrArg D.obj.fil (sub_sub_cancel 1 i).symm).le) }
  property := by have : FiniteDimensional F D.obj := D.2; infer_instance

/-- `0 → D' → D → D'' → 0` is short exact in `Fil_F`: short exact on underlying spaces, `D'` with
the subspace and `D''` with the quotient filtration of `D` (both maps strict).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §6.2, unnumbered (p. 75).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.28 (p. 98).
Catalogue: nt-def-short-exact-sequence-in-fil-f. -/
def IsShortExact {D₁ D₂ D₃ : FDFilteredVectCat F} (f : D₁ ⟶ D₂) (g : D₂ ⟶ D₃) : Prop :=
  Function.Injective f.hom.hom ∧ Function.Surjective g.hom.hom ∧
    FilteredVectCat.IsStrictExact f.hom g.hom

/-- The associated graded functor `gr : Fil_F → Gr_{F,f}`, `gr(D)_i = Fil^i D / Fil^{i+1} D`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §6.2, unnumbered (p. 75).
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered (end, p. 141).
Catalogue: nt-con-associated-graded-functor. -/
def gr : FDFilteredVectCat F ⥤ FDGradedVectCat F where
  obj D := ⟨fun i => ModuleCat.of F
    (↥(D.obj.fil i) ⧸ (D.obj.fil (i + 1)).comap (D.obj.fil i).subtype), by
    have : FiniteDimensional F D.obj := D.2
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := wellFounded_gt.has_min (Set.range D.obj.fil) ⟨_, 0, rfl⟩
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := wellFounded_lt.has_min (Set.range D.obj.fil) ⟨_, 0, rfl⟩
    have hA (i : ℤ) : D.obj.fil i ≤ D.obj.fil a := (D.obj.antitone (min_le_right a i)).trans
      ((D.obj.antitone (min_le_left a i)).eq_of_not_lt (ha _ ⟨_, rfl⟩)).ge
    have hB (i : ℤ) : D.obj.fil b ≤ D.obj.fil i := ((D.obj.antitone (le_max_left b i)).eq_of_not_lt
      (hb _ ⟨_, rfl⟩)).ge.trans (D.obj.antitone (le_max_right b i))
    refine Module.Finite.of_injective (LinearMap.pi fun q : Finset.Ico a b => component F ℤ
      (fun i => ↥(D.obj.fil i) ⧸ (D.obj.fil (i + 1)).comap (D.obj.fil i).subtype) q.1)
      fun x y h => DirectSum.ext fun q => ?_
    by_cases hq : q ∈ Finset.Ico a b
    · exact congrFun h ⟨q, hq⟩
    have : D.obj.fil q ≤ D.obj.fil (q + 1) := by
      rcases lt_or_ge q a with hq' | hq'
      · exact (hA q).trans (D.obj.antitone (by omega))
      · exact (D.obj.antitone (not_lt.1 fun h' => hq (Finset.mem_Ico.2 ⟨hq', h'⟩))).trans (hB _)
    have hs : Subsingleton (↥(D.obj.fil q) ⧸ (D.obj.fil (q + 1)).comap (D.obj.fil q).subtype) :=
      Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun y _ => this y.2)
    exact @Subsingleton.elim _ hs _ _⟩
  map {D E} f := ObjectProperty.homMk fun i => ModuleCat.ofHom <| Submodule.mapQ _ _
    (f.hom.hom.restrict fun x hx => Submodule.map_le_iff_le_comap.1 (f.hom.map_fil i) hx)
    fun x (hx : x.1 ∈ D.obj.fil (i + 1)) =>
      Submodule.map_le_iff_le_comap.1 (f.hom.map_fil (i + 1)) hx
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end FDFilteredVectCat
