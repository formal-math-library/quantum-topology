import Canon.AlgebraicGeometry.Sites.Sheafification
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace NT.Witnesses.AlgebraicGeometry.Sites.Sheafification

open CategoryTheory Opposite

/-- The objects of the small étale site of `Spec ℝ`: `Spec ℝ` and `Spec ℂ`. -/
inductive EtR : Type
  | re
  | cx

namespace EtR

/-- Morphisms of `ℝ`-schemes between `Spec ℝ` and `Spec ℂ`; an endomorphism of `Spec ℂ` is
`false` (identity) or `true` (complex conjugation). -/
def Hom : EtR → EtR → Type
  | re, re => Unit
  | cx, re => Unit
  | re, cx => Empty
  | cx, cx => Bool

/-- Identities. -/
def id : (X : EtR) → Hom X X
  | re => ()
  | cx => false

/-- Composition (diagrammatic order); automorphisms of `Spec ℂ` compose by `xor`. -/
def comp : {X Y Z : EtR} → Hom X Y → Hom Y Z → Hom X Z
  | re, re, re, _, _ => ()
  | re, re, cx, _, g => (g : Empty).elim
  | re, cx, _, f, _ => (f : Empty).elim
  | cx, re, re, _, _ => ()
  | cx, re, cx, _, g => (g : Empty).elim
  | cx, cx, re, _, _ => ()
  | cx, cx, cx, a, b => xor a b

instance : Category EtR where
  Hom := Hom
  id := id
  comp := comp
  id_comp {X Y} f := by
    cases X <;> cases Y <;> first | rfl | exact (f : Empty).elim | (cases f <;> rfl)
  comp_id {X Y} f := by
    cases X <;> cases Y <;> first | rfl | exact (f : Empty).elim | (cases f <;> rfl)
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first
      | rfl
      | exact (f : Empty).elim
      | exact (g : Empty).elim
      | exact (h : Empty).elim
      | (cases (f : Bool) <;> cases (g : Bool) <;> cases (h : Bool) <;> rfl)

/-- The structure morphism `Spec ℂ → Spec ℝ`. -/
def toRe : cx ⟶ re := ()

/-- Complex conjugation, as an automorphism of `Spec ℂ` over `Spec ℝ`. -/
def conj : cx ⟶ cx := true

/-- A morphism from `Spec ℂ` to every object. -/
def fromCx : (X : EtR) → (cx ⟶ X)
  | re => toRe
  | cx => 𝟙 cx

theorem endo_comp_self (b : cx ⟶ cx) : b ≫ b = 𝟙 cx := by
  cases (b : Bool) <;> rfl

/-- Any span completes to a commuting square (with `Spec ℂ` at the corner). -/
theorem rightOreCondition : GrothendieckTopology.RightOreCondition EtR := by
  intro X Y Z yx zx
  cases X
  · exact ⟨cx, fromCx Y, fromCx Z, rfl⟩
  · cases Y
    · exact (yx : Empty).elim
    cases Z
    · exact (zx : Empty).elim
    refine ⟨cx, zx, yx, ?_⟩
    change xor (zx : Bool) yx = xor (yx : Bool) zx
    exact Bool.xor_comm _ _

end EtR

open EtR

/-- The étale topology of `Spec ℝ` on `EtR`: a sieve covers iff it is non-empty. -/
def etaleTopology : GrothendieckTopology EtR :=
  GrothendieckTopology.atomic rightOreCondition

/-- Galois descent: a presheaf of sets on `EtR` is a sheaf as soon as restriction along
`Spec ℂ → Spec ℝ` is a bijection onto the conjugation-invariant sections. -/
theorem isSheaf_of_descent (P : EtRᵒᵖ ⥤ Type)
    (h : ∀ x : P.obj (op cx), P.map conj.op x = x → ∃! y, P.map toRe.op y = x) :
    Presieve.IsSheaf etaleTopology P := by
  rintro X S (⟨Y, f, hf⟩ : ∃ (Y : EtR) (f : Y ⟶ X), S f)
  by_cases h1 : S (𝟙 X)
  · rw [Sieve.id_mem_iff_eq_top.1 h1]
    exact Presieve.isSheafFor_top P
  cases X <;> cases Y
  · exact (h1 hf).elim
  · have hS : S = Sieve.generate (Presieve.singleton toRe) := by
      ext Z g
      cases Z
      · refine ⟨fun hg => (h1 hg).elim, ?_⟩
        rintro ⟨_, k, _, ⟨⟩, -⟩
        exact (k : Empty).elim
      · exact ⟨fun _ => ⟨cx, 𝟙 cx, toRe, ⟨⟩, rfl⟩, fun _ => hf⟩
    rw [hS, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_singleton]
    intro x hx
    apply h x
    simpa using hx conj (𝟙 cx) rfl
  · exact (f : Empty).elim
  · exact (h1 (by simpa [endo_comp_self] using S.downward_closed hf f)).elim

section Descent

variable {A B : Type} [Group A] [Group B] (i : A →* B) (σ : B →* B)

/-- Values of the descent presheaf. -/
def descObj (A B : Type) [Group A] [Group B] : EtR → GrpCat.{0}
  | re => GrpCat.of A
  | cx => GrpCat.of B

/-- Restriction maps of the descent presheaf. -/
def descMap : {X Y : EtR} → (X ⟶ Y) → (descObj A B Y ⟶ descObj A B X)
  | re, re, _ => 𝟙 _
  | cx, re, _ => GrpCat.ofHom i
  | re, cx, f => (f : Empty).elim
  | cx, cx, b => GrpCat.ofHom (cond b σ (MonoidHom.id B))

theorem descMap_comp (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i) :
    ∀ {X Y Z : EtR} (a : X ⟶ Y) (b : Y ⟶ Z),
      descMap i σ (a ≫ b) = descMap i σ b ≫ descMap i σ a := by
  intro X Y Z a b
  cases X <;> cases Y <;> cases Z
  all_goals first
    | exact (a : Empty).elim
    | exact (b : Empty).elim
    | skip
  · rfl
  · ext x
    rfl
  · ext x
    cases (a : Bool)
    · rfl
    · exact (DFunLike.congr_fun hi x).symm
  · ext x
    cases (a : Bool) <;> cases (b : Bool)
    · rfl
    · rfl
    · rfl
    · exact (DFunLike.congr_fun hσ x).symm

def descPresheaf (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i) : EtRᵒᵖ ⥤ GrpCat.{0} where
  obj X := descObj A B X.unop
  map f := descMap i σ f.unop
  map_id X := by
    cases X using Opposite.rec with | op X => cases X <;> rfl
  map_comp f g := descMap_comp i σ hσ hi g.unop f.unop

/-- Galois descent for the descent presheaf: it is a sheaf when `i` is injective onto the
`σ`-invariants. -/
theorem descPresheaf_isSheaf (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i)
    (hinj : Function.Injective i) (hfix : ∀ b, σ b = b → ∃ a, i a = b) :
    Presheaf.IsSheaf etaleTopology (descPresheaf i σ hσ hi) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := forget GrpCat.{0}),
    isSheaf_iff_isSheaf_of_type]
  apply isSheaf_of_descent
  intro x hx
  change σ x = x at hx
  obtain ⟨a, rfl⟩ := hfix x hx
  exact ⟨a, rfl, fun y hy => hinj hy⟩

variable {A' B' : Type} [Group A'] [Group B'] (i' : A' →* B') (σ' : B' →* B')
  (φA : A →* A') (φB : B →* B')

/-- Components of a morphism of descent presheaves. -/
def descHomApp : (X : EtR) → (descObj A B X ⟶ descObj A' B' X)
  | re => GrpCat.ofHom φA
  | cx => GrpCat.ofHom φB

/-- A morphism of descent presheaves, from maps on `Spec ℝ`- and `Spec ℂ`-sections compatible
with restriction and conjugation. -/
def descHom (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i)
    (hσ' : σ'.comp σ' = MonoidHom.id B') (hi' : σ'.comp i' = i')
    (h₁ : φB.comp i = i'.comp φA) (h₂ : φB.comp σ = σ'.comp φB) :
    descPresheaf i σ hσ hi ⟶ descPresheaf i' σ' hσ' hi' where
  app X := descHomApp φA φB X.unop
  naturality {X Y} f := by
    cases X using Opposite.rec with | op X =>
    cases Y using Opposite.rec with | op Y =>
    obtain ⟨f⟩ := f
    cases X <;> cases Y
    · rfl
    · ext x
      change φB (i x) = i' (φA x)
      exact DFunLike.congr_fun h₁ x
    · exact (f : Empty).elim
    · ext x
      cases (f : Bool)
      · rfl
      · change φB (σ x) = σ' (φB x)
        exact DFunLike.congr_fun h₂ x

end Descent

section Kummer

open Complex

/-- `𝔾ₘ(Spec ℝ) → 𝔾ₘ(Spec ℂ)`: the inclusion `ℝˣ → ℂˣ`. -/
noncomputable def gmRes : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom

/-- The Galois action on `𝔾ₘ(Spec ℂ) = ℂˣ`: complex conjugation. -/
noncomputable def gmConj : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

theorem gmConj_gmConj : gmConj.comp gmConj = MonoidHom.id ℂˣ := by
  ext u
  simp [gmConj]

theorem gmConj_gmRes : gmConj.comp gmRes = gmRes := by
  ext u
  simp [gmConj, gmRes]

/-- `ℤˣ = {±1} → Kˣ`. -/
def intUnits (K : Type) [Field K] : ℤˣ →* Kˣ := Units.map (Int.castRingHom K).toMonoidHom

/-- In a field, the image of `{±1}` is the kernel of squaring on units. -/
theorem range_intUnits_eq_ker_sq (K : Type) [Field K] :
    (intUnits K).range = (powMonoidHom 2 : Kˣ →* Kˣ).ker := by
  ext u
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp
    · rw [MonoidHom.mem_ker, powMonoidHom_apply]
      exact Units.ext (by simp [intUnits])
  · intro hu
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hu
    have h : (u : K) * u = 1 := by
      rw [← sq, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact ⟨1, Units.ext (by simp [intUnits, h])⟩
    · exact ⟨-1, Units.ext (by simp [intUnits, h])⟩

theorem intUnits_injective (K : Type) [Field K] [CharZero K] :
    Function.Injective (intUnits K) :=
  Units.map_injective (f := (Int.castRingHom K).toMonoidHom) Int.cast_injective

/-- Every unit of `ℂ` is a square. -/
theorem exists_sq_eq (s : ℂˣ) : ∃ t : ℂˣ, t ^ 2 = s := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) two_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by simpa using hz.symm)
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

theorem gmRes_injective : Function.Injective gmRes :=
  Units.map_injective (f := Complex.ofRealHom.toMonoidHom) Complex.ofReal_injective

/-- A conjugation-invariant unit of `ℂ` is real. -/
theorem exists_gmRes_eq (b : ℂˣ) (hb : gmConj b = b) : ∃ a, gmRes a = b := by
  have h : (starRingEnd ℂ) (b : ℂ) = b := congrArg Units.val hb
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  exact ⟨Units.mk0 r hr0, Units.ext (by simp [gmRes, hr])⟩

/-- The sheaf `μ₂ = {±1}` on the étale site of `Spec ℝ` (trivial Galois action). -/
noncomputable def muTwo : Sheaf etaleTopology GrpCat.{0} :=
  ⟨descPresheaf (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) rfl rfl,
    descPresheaf_isSheaf _ _ _ _ Function.injective_id fun b _ => ⟨b, rfl⟩⟩

/-- The sheaf `𝔾ₘ` on the étale site of `Spec ℝ`: `ℝˣ` on `Spec ℝ`, `ℂˣ` on `Spec ℂ`. -/
noncomputable def gm : Sheaf etaleTopology GrpCat.{0} :=
  ⟨descPresheaf gmRes gmConj gmConj_gmConj gmConj_gmRes,
    descPresheaf_isSheaf _ _ _ _ gmRes_injective exists_gmRes_eq⟩

/-- The inclusion `μ₂ → 𝔾ₘ`. -/
noncomputable def kummerAlpha : muTwo ⟶ gm :=
  ⟨descHom _ _ _ _ (intUnits ℝ) (intUnits ℂ) rfl rfl gmConj_gmConj gmConj_gmRes
    (by ext; simp [intUnits, gmRes]) (by ext; simp [intUnits, gmConj])⟩

/-- The Kummer map `𝔾ₘ → 𝔾ₘ`, `u ↦ u²`. -/
noncomputable def kummerBeta : gm ⟶ gm :=
  ⟨descHom _ _ _ _ (powMonoidHom 2) (powMonoidHom 2) gmConj_gmConj gmConj_gmRes gmConj_gmConj
    gmConj_gmRes (by ext; simp [gmRes]) (by ext; simp [gmConj])⟩

/-- The Kummer sequence `1 → μ₂ → 𝔾ₘ --(·)²--> 𝔾ₘ → 1` (`n = 2`) on the étale site of
`Spec ℝ` is a short exact sequence of sheaves of groups. On `Spec ℝ` it reads
`1 → {±1} → ℝˣ → ℝˣ`, on `Spec ℂ` it reads `1 → {±1} → ℂˣ → ℂˣ`, and squaring is locally
surjective because every section becomes a square after restriction to `Spec ℂ`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Stacks Project, Tag 03PL (the Kummer sequence, `n = 2`, `X = Spec ℝ`); Ducros, Étale
cohomology of schemes and analytic spaces, arXiv:1101.0683. Catalogue:
nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem kum2 : Sheaf.GrpShortExact kummerAlpha kummerBeta where
  injective U := by
    cases U
    · exact intUnits_injective ℝ
    · exact intUnits_injective ℂ
  range_eq_ker U := by
    cases U
    · exact range_intUnits_eq_ker_sq ℝ
    · exact range_intUnits_eq_ker_sq ℂ
  isLocallySurjective := by
    constructor
    intro U s
    refine ⟨cx, fromCx U, ?_⟩
    cases U
    · obtain ⟨t, ht⟩ := exists_sq_eq (gmRes s)
      exact ⟨t, ht⟩
    · obtain ⟨t, ht⟩ := exists_sq_eq s
      exact ⟨t, ht⟩

/-- Squaring `𝔾ₘ → 𝔾ₘ` is not surjective on sections over `Spec ℝ` (`-1` is not a square), so
in `kum2` local surjectivity is not sectionwise surjectivity. -/
theorem kummerBeta_not_surjective_re :
    ¬ Function.Surjective (kummerBeta.hom.app (op re)).hom := by
  intro h
  have h' : ∀ y : ℝˣ, ∃ r : ℝˣ, r ^ 2 = y := h
  obtain ⟨r, hr⟩ := h' (-1)
  have h2 : (r : ℝ) ^ 2 = -1 := by
    simpa using congrArg Units.val hr
  nlinarith [sq_nonneg (r : ℝ)]

end Kummer

end NT.Witnesses.AlgebraicGeometry.Sites.Sheafification
