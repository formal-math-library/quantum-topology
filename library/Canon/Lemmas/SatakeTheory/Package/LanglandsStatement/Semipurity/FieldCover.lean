import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsStatement.Semipurity.NilpotentLattice
import Canon.Lemmas.LanglandsStatement.Semipurity.OperatorTransport
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitBound

/-!
# Fields with stable lattices along an orbit

An action of a unipotent group on an affine open gives, near a point where it is free on tangent
vectors, independent fields with stable lattices for a module on which its fields act locally
nilpotently. An automorphism under which the module is invariant moves such data to the image of
the open, so the bound of `Semipurity.subsingleton_ext_of_fields_cover` holds along whole orbits.

## Main results

* `Semipurity.exists_hasFieldLattices_of_nilpotent`
* `Semipurity.HasFieldLattices.of_iso`, `Semipurity.HasFieldLattices.transport`
* `Semipurity.HasFieldLattices.image`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

section Triangular

variable {R D : Type*} [CommRing R] [Ring D] {k : Type*} [Field k] [Algebra k R] [Algebra k D]
  {ψ : R →+* D} (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c) {N : Type*} [AddCommGroup N]
  [Module D N] {s : ℕ} {ξ : Fin s → D}

include hk in
/-- A finitely generated module on which a triangular family of elements acts locally nilpotently
is a lattice module for the elements themselves. -/
theorem isLatticeModule_self [Module.Finite D N] (hnil : ∀ i, ∀ m : N, ∃ a : ℕ, ξ i ^ a • m = 0)
    (hbr : ∀ i j, i < j → ξ j * ξ i - ξ i * ξ j ∈ Submodule.span k (ξ '' Set.Ioi i)) :
    IsLatticeModule ψ ξ N := by
  classical
  refine isLatticeModule_of_nilpotent (k := k) hk ξ hnil hbr ξ (fun j i => if i = j then 1 else 0)
    fun j => ?_
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_mul]) (by simp),
    if_pos rfl, map_one, one_mul]

include hk in
/-- The commutators of a triangular family are combinations of it by functions. -/
theorem commutator_mem_range_combination
    (hbr : ∀ i j, i < j → ξ j * ξ i - ξ i * ξ j ∈ Submodule.span k (ξ '' Set.Ioi i)) (i j : Fin s) :
    ξ i * ξ j - ξ j * ξ i ∈ (combination ψ ξ).range := by
  have hmem : ξ i * ξ j - ξ j * ξ i ∈ Submodule.span k (Set.range ξ) := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [← neg_sub (ξ j * ξ i)]
      exact neg_mem (Submodule.span_mono (Set.image_subset_range _ _) (hbr i j h))
    · rw [sub_self]; exact zero_mem _
    · exact Submodule.span_mono (Set.image_subset_range _ _) (hbr j i h)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  exact ⟨fun a => algebraMap k R (c a), by
    simp only [combination_apply, hk, smul_eq_mul, ← Algebra.smul_def, hc]⟩

include hk in
/-- The same for any other spelling of the operations. -/
theorem isLatticeModule_triangular {mul sub : D → D → D} {pow : D → ℕ → D} {sm : D → N → N} {z : N}
    (hnil : ∀ i, ∀ m : N, ∃ a : ℕ, sm (pow (ξ i) a) m = z)
    (hbr : ∀ i j, i < j → sub (mul (ξ j) (ξ i)) (mul (ξ i) (ξ j)) ∈
      Submodule.span k (ξ '' Set.Ioi i)) (hfin : Module.Finite D N)
    (hmul : ∀ P Q, mul P Q = P * Q) (hsub : ∀ P Q, sub P Q = P - Q) (hpow : ∀ P n, pow P n = P ^ n)
    (hsm : ∀ P x, sm P x = P • x) (hz : z = 0) : IsLatticeModule ψ ξ N ∧
      ∀ i j, sub (mul (ξ i) (ξ j)) (mul (ξ j) (ξ i)) ∈ (combination ψ ξ).range := by
  subst hz
  obtain rfl : mul = (· * ·) := funext₂ hmul
  obtain rfl : sub = (· - ·) := funext₂ hsub
  obtain rfl : pow = (· ^ ·) := funext₂ hpow
  obtain rfl : sm = (· • ·) := funext₂ hsm
  exact ⟨isLatticeModule_self hk hnil hbr, commutator_mem_range_combination hk hbr⟩

end Triangular

theorem mem_span_of_smul_eq {k D : Type*} [Semiring k] {r' r : Semiring D}
    {m' : @Module k D _ r'.toAddCommMonoid} {m : @Module k D _ r.toAddCommMonoid} {s : Set D}
    {x : D} (hx : x ∈ @Submodule.span k D _ r'.toAddCommMonoid m' s) (h : r' = r)
    (hm : ∀ c x, @HSMul.hSMul k D D (@instHSMul k D m'.toSMul) c x =
      @HSMul.hSMul k D D (@instHSMul k D m.toSMul) c x) :
    x ∈ @Submodule.span k D _ r.toAddCommMonoid m s := by
  subst h
  obtain rfl : m' = m := Module.ext' _ _ hm
  exact hx

section Change

/-- A ring homomorphism, read with equal structures on both sides. -/
def ringHomOfEq {D E : Type*} {r' r : Semiring D} {s' s : Semiring E} (hr : r' = r) (hs : s' = s)
    (f : @RingHom D E r'.toNonAssocSemiring s'.toNonAssocSemiring) :
    @RingHom D E r.toNonAssocSemiring s.toNonAssocSemiring :=
  let φ : D → E :=
    @DFunLike.coe _ _ _ (@RingHom.instFunLike D E r'.toNonAssocSemiring s'.toNonAssocSemiring) f
  @RingHom.mk D E _ _ (@MonoidHom.mk D E _ _ (@OneHom.mk D E _ _ φ
    (by subst hr hs; exact map_one f)) (by subst hr hs; exact map_mul f))
    (by subst hr hs; exact map_zero f) (by subst hr hs; exact map_add f)

variable {R R' D D' : Type*} [CommRing R] [CommRing R'] [Ring D] [Ring D'] {ψ : R →+* D}
  {ψ' : R' →+* D'} {τ : D →+* D'} {σ : R → R'} (hψ : ∀ a, τ (ψ a) = ψ' (σ a)) {N N' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [Module D N] [Module D' N']

include hψ in
theorem map_mem_range_combination (ι : N →+ N') (hι : ∀ P x, ι (P • x) = τ P • ι x) {r : ℕ}
    {m : Fin r → N} {m' : Fin r → N'} (hm : ∀ a, m' a = ι (m a)) {y : N}
    (hy : y ∈ (combination ψ m).range) : ι y ∈ (combination ψ' m').range := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨fun a => σ (c a), ?_⟩
  simp only [combination_apply, map_sum, hι, hψ, hm]

include hψ in
theorem bracket_mem_range_combination {V V' : Type*} {val : V → D} {val' : V' → D'} {d : ℕ}
    {v : Fin d → V} {v' : Fin d → V'} {u : Fin d → D} {u' : Fin d → D'} {mul sub : D → D → D}
    {mul' sub' : D' → D' → D'} {a b : Fin d}
    (hbr : sub (mul (val (v a)) (val (v b))) (mul (val (v b)) (val (v a))) ∈
      (combination ψ u).range)
    (hv : ∀ a, val' (v' a) = τ (val (v a))) (hu : ∀ a, u a = val (v a))
    (hu' : ∀ a, u' a = val' (v' a)) (hmul : ∀ P Q, mul P Q = P * Q) (hsub : ∀ P Q, sub P Q = P - Q)
    (hmul' : ∀ P Q, mul' P Q = P * Q) (hsub' : ∀ P Q, sub' P Q = P - Q) :
    sub' (mul' (val' (v' a)) (val' (v' b))) (mul' (val' (v' b)) (val' (v' a))) ∈
      (combination ψ' u').range := by
  rw [hsub', hmul', hmul', hv, hv, ← map_mul, ← map_mul, ← map_sub]
  rw [hsub, hmul, hmul] at hbr
  exact map_mem_range_combination (τ := τ) hψ τ.toAddMonoidHom (fun P x => map_mul τ P x)
    (fun a => by rw [hu', hu, hv]; rfl) hbr

include hψ in
theorem isLatticeModule_map {d : ℕ} {u : Fin d → D} {u' : Fin d → D'}
    (hlat : IsLatticeModule ψ u N) (hv : ∀ a, u' a = τ (u a))
    (ι : N →+ N') (hι : ∀ P x, ι (P • x) = τ P • ι x) (hsurj : Function.Surjective ι) :
    IsLatticeModule ψ' u' N' := by
  classical
  obtain ⟨hfin, hlat⟩ := hlat
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨t, ht⟩ := hfin
    refine ⟨t.image ι, eq_top_iff.2 fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ Submodule.span D (t : Set N) := ht ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
    | smul P x _ hx => rw [hι]; exact Submodule.smul_mem _ _ (hx trivial)
  · choose t ht using hsurj
    obtain ⟨r, m, hs, hm⟩ := hlat (s.image t)
    refine ⟨r, fun a => ι (m a), fun y hy => ?_, fun j a => ?_⟩
    · rw [← ht y]
      exact map_mem_range_combination hψ ι hι (fun _ => rfl) (hs _ (Finset.mem_image_of_mem _ hy))
    · rw [hv, ← hι]
      exact map_mem_range_combination hψ ι hι (fun _ => rfl) (hm j a)

end Change

attribute [local instance] sectionsAlgebra opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {d : ℕ}

/-- A finitely generated module of sections on which a triangular family of operators acts
locally nilpotently is a lattice module for them, and their commutators are combinations of them
by functions. -/
theorem isLatticeModule_operators [CharZero k] {W : X.left.Opens}
    [hfin : Module.Finite (differentialOperatorsOn X W) (sectionsModule X M W)]
    (ξ : Fin d → differentialOperatorsOn X W)
    (hnil : ∀ a, ∀ m : sectionsModule X M W, ∃ N : ℕ, ξ a ^ N • m = 0)
    (hbr : ∀ a b, a < b → ξ b * ξ a - ξ a * ξ b ∈ Submodule.span k (ξ '' Set.Ioi a)) :
    IsLatticeModule (functionOperators X W) ξ ((sectionsAt W).obj M) ∧
      ∀ a b, ξ a * ξ b - ξ b * ξ a ∈ (combination (functionOperators X W)
        fun a => (show (differentialOperatorSheaf X).obj.obj (op W) from ξ a)).range :=
  isLatticeModule_triangular (k := k) (D := (differentialOperatorSheaf X).obj.obj (op W))
    (N := (sectionsAt W).obj M)
    (fun c => show functionOperators X W (algebraMap k _ c) =
      algebraMap k ((differentialOperatorSheaf X).obj.obj (op W)) c from
        functionOperators_algebraMap c) hnil
    (fun a b h => mem_span_of_smul_eq (r' := (differentialOperatorsOn X W).toSemiring)
      (r := Ring.toSemiring (R := (differentialOperatorSheaf X).obj.obj (op W))) (hbr a b h)
      (sections_semiring_eq X W) fun _ _ => rfl)
    (finite_of_eq (m' := instModuleSectionsModule X M W) (m := ((sectionsAt W).obj M).isModule)
      (sections_semiring_eq X W) (fun _ _ => rfl) hfin)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl

/-- A triangular family of locally nilpotent vector fields, independent at a point, gives fields
with stable lattices near the point. -/
theorem exists_hasFieldLattices_of_nilpotent [CharZero k] [Smooth X.hom] (hM : IsCoherentDModule M)
    {W : X.left.Opens} (hW : IsAffineOpen W) (v : Fin d → vectorFields X W)
    (hnil : ∀ a, ∀ m : sectionsModule X M W, ∃ N : ℕ, (v a).1 ^ N • m = 0)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun a => (v a).1) '' Set.Ioi a))
    (f : Fin d → Γ(X.left, W)) {x : X.left}
    (hx : x ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices M d U := by
  classical
  obtain ⟨-, hfin⟩ := isCoherentDModule_iff_forall_finite.1 hM
  let g := (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det
  have := hfin W hW
  obtain ⟨hlat, hbr'⟩ := isLatticeModule_operators (fun a => (v a).1) hnil hbr
  let hgW := X.left.basicOpen_le g
  refine ⟨_, hW.basicOpen g, hx, fun a => restrictVectorField hgW (v a),
    fun b => restrictSections X hgW (f b), fun a b => bracket_mem_range_restrict hgW v (hbr' a b),
    ?_, isLatticeModule_basicOpen (isChartModule_of_isCoherentDModule W hW hM) hW hlat g rfl hgW⟩
  have hu : IsUnit (restrictSections X hgW
      (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det) :=
    X.left.toRingedSpace.isUnit_res_basicOpen g
  rw [AlgHom.map_det] at hu
  convert hu using 2
  ext a b
  exact vectorFieldDerivation_restrict hgW (v a) (f b)

/-- Fields with stable lattices pass along isomorphisms of modules. -/
theorem HasFieldLattices.of_iso [CharZero k] {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : M ≅ N) {U : X.left.Opens} (h : HasFieldLattices M d U) : HasFieldLattices N d U := by
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  refine ⟨v, f, hbr, hdet, ?_⟩
  let φ : (sectionsAt U).obj M ≅ (sectionsAt U).obj N := (sectionsAt U).mapIso e
  refine ⟨@Module.Finite.equiv _ _ _ _ _ _ _ _ hlat.1 φ.toLinearEquiv, fun s => ?_⟩
  classical
  obtain ⟨r, m, hs, hm⟩ := hlat.2 (s.image φ.toLinearEquiv.symm)
  have key : ∀ y ∈ (combination (functionOperators X U) m).range, φ.toLinearEquiv y ∈
      (combination (functionOperators X U) fun a => φ.toLinearEquiv (m a)).range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, by simp only [combination_apply, map_sum, map_smul]⟩
  refine ⟨r, fun a => φ.toLinearEquiv (m a), fun y hy => ?_, fun j a => ?_⟩
  · simpa using key _ (hs _ (Finset.mem_image_of_mem _ hy))
  · exact (φ.toLinearEquiv.map_smul (v j).1 (m a)) ▸ key _ (hm j a)

section Transport

variable {Y : Over (Spec (CommRingCat.of k))} (e : X ≅ Y) (U : Y.left.Opens)

/-- The image of a vector field under an isomorphism. -/
def transportVectorField (P : vectorFields X (e.hom.left ⁻¹ᵁ U)) : vectorFields Y U :=
  ⟨transportOperators e.hom (T := e.hom.left ⁻¹ᵁ U) le_rfl P.1, fun V a b => by
    refine (sectionsPullback e.hom V.1).injective ?_
    simp only [map_add, map_mul, transportOperators_apply]
    exact vectorFields_leibniz P _ _ _⟩

theorem vectorFieldDerivation_transportVectorField (P : vectorFields X (e.hom.left ⁻¹ᵁ U))
    (a : Γ(X.left, e.hom.left ⁻¹ᵁ U)) :
    vectorFieldDerivation (transportVectorField e U P) ((sectionsPullback e.hom U).symm a) =
      (sectionsPullback e.hom U).symm (vectorFieldDerivation P a) := by
  refine (sectionsPullback e.hom U).injective ?_
  rw [AlgEquiv.apply_symm_apply]
  refine (transportOperators_apply e.hom le_rfl P.1 ⟨U, le_rfl⟩ _).trans ?_
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- The images of vector fields under an isomorphism. -/
def transportFields (v : Fin d → vectorFields X (e.hom.left ⁻¹ᵁ U)) : Fin d → vectorFields Y U :=
  fun a => transportVectorField e U (v a)

/-- Conjugation by an isomorphism on sections of the sheaves of operators. -/
def transportSections : (differentialOperatorSheaf X).obj.obj (op (e.hom.left ⁻¹ᵁ U)) →+*
    (differentialOperatorSheaf Y).obj.obj (op U) :=
  ringHomOfEq (sections_semiring_eq X (e.hom.left ⁻¹ᵁ U)) (sections_semiring_eq Y U)
    (transportOperators e.hom (T := e.hom.left ⁻¹ᵁ U) le_rfl).toRingHom

theorem transportSections_functionOperators (a : Γ(X.left, e.hom.left ⁻¹ᵁ U)) :
    transportSections e U (functionOperators X (e.hom.left ⁻¹ᵁ U) a) =
      functionOperators Y U ((sectionsPullback e.hom U).symm a) := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  refine (sectionsPullback e.hom V.1).injective ?_
  refine (transportOperators_apply e.hom le_rfl _ V s).trans ?_
  change restrictSections X _ a * _ =
    sectionsPullback e.hom V.1 (restrictSections Y V.2 ((sectionsPullback e.hom U).symm a) * s)
  rw [map_mul, sectionsPullback_restrictSections, AlgEquiv.apply_symm_apply]

/-- The sections of a module on the preimage of an open are those of its image on the open. -/
def transportSectionsHom :
    (sectionsAt (e.hom.left ⁻¹ᵁ U)).obj M →+ (sectionsAt U).obj ((transportModules e).obj M) where
  toFun s := s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem transportSectionsHom_smul
    (P : (differentialOperatorSheaf X).obj.obj (op (e.hom.left ⁻¹ᵁ U)))
    (s : (sectionsAt (e.hom.left ⁻¹ᵁ U)).obj M) :
    transportSectionsHom e U (P • s) = transportSections e U P • transportSectionsHom e U s :=
  (congrArg (fun Q : (differentialOperatorSheaf X).obj.obj (op (e.hom.left ⁻¹ᵁ U)) => Q • s)
    ((transportOperators_transportOperators e.hom_inv_id le_rfl
        (inv_preimage_hom_preimage e U).le le_rfl P).trans (Subtype.ext rfl))).symm

/-- Fields with stable lattices on the preimage of an open give them on the open for the module
pushed forward. -/
theorem HasFieldLattices.transport [CharZero k]
    (h : HasFieldLattices M d (e.hom.left ⁻¹ᵁ U)) :
    HasFieldLattices ((transportModules e).obj M) d U := by
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  refine ⟨transportFields e U v, fun b => (sectionsPullback e.hom U).symm (f b), fun a b =>
    bracket_mem_range_combination (transportSections_functionOperators e U) (hbr a b) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl, ?_, isLatticeModule_map (transportSections_functionOperators e U) hlat
        (fun _ => rfl) (transportSectionsHom e U) (transportSectionsHom_smul e U) fun s => ⟨s, rfl⟩⟩
  have h := hdet.map (sectionsPullback e.hom U).symm
  rw [AlgEquiv.map_det] at h
  convert h using 2
  ext a b
  exact vectorFieldDerivation_transportVectorField e U (v a) (f b)

end Transport

/-- A module invariant under an automorphism has fields with stable lattices on the image of an
open on which it has them. -/
theorem HasFieldLattices.image [CharZero k] (e : X ≅ X) (i : (transportModules e).obj M ≅ M)
    {U : X.left.Opens} (h : HasFieldLattices M d U) :
    HasFieldLattices M d (e.inv.left ⁻¹ᵁ U) := by
  refine (HasFieldLattices.transport e _ ?_).of_iso i
  rwa [← Scheme.Hom.comp_preimage, ← Over.comp_left, e.hom_inv_id]

end SatakePackage.Semipurity
