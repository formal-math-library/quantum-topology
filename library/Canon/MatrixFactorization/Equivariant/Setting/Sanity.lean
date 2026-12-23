import Canon.MatrixFactorization.Equivariant.Setting
import Canon.AlgebraicSet.Affine
import Canon.Lemmas.MatrixFactorization.EquivariantGroup
import Canon.MatrixFactorization.Equivariant.Cochain
import Canon.MatrixFactorization.Equivariant.Group
import Canon.OblomkovRozansky.FreeHilbert
import Canon.OblomkovRozansky.Space
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Adjoin.FG

/-!
# Examples of spaces with an action of `G × B^ℓ × T_sc`
-/

noncomputable section

namespace MatrixFactorization.SettingSanity

variable {n ℓ : ℕ}

/-- The vectors on which one copy of the Borel subgroup and the scalars `λ⁻²` act. -/
def VectorPoint (n : ℕ) {ℓ : ℕ} (_k : Fin ℓ) : Type := Fin n → ℂ

instance instVectorAction (k : Fin ℓ) : MulAction (EquivGroup Unit n ℓ) (VectorPoint n k) where
  smul h v := ((h.2.2.1 : ℂ) ^ 2)⁻¹ •
    Matrix.mulVec ((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) v
  one_smul v := by
    show (((1 : ℂˣ) : ℂ) ^ 2)⁻¹ • Matrix.mulVec
      (((1 : borelSubgroup n) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) v = (v : Fin n → ℂ)
    simp
    exact Matrix.one_mulVec (v : Fin n → ℂ)
  mul_smul g h v := by
    show (((g.2.2.1 * h.2.2.1 : ℂˣ) : ℂ) ^ 2)⁻¹ • Matrix.mulVec
        (((g.2.1 k * h.2.1 k : borelSubgroup n) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) v =
      ((g.2.2.1 : ℂ) ^ 2)⁻¹ • Matrix.mulVec
        ((g.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        (((h.2.2.1 : ℂ) ^ 2)⁻¹ •
          Matrix.mulVec ((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) v)
    simp [Matrix.mulVec_smul, mul_pow, smul_smul, mul_comm]
    exact (Matrix.mulVec_mulVec (v : Fin n → ℂ)
      ((g.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).symm

/-- The coordinate functions on the vectors. -/
def coordinates (n : ℕ) : Subalgebra ℂ ((Fin n → ℂ) → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i v => v i)

/-- A vector space is an affine variety with its coordinate functions. -/
theorem isCoordinateRing_coordinates : IsCoordinateRing (coordinates n) :=
  isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    (fun v w h => funext fun i => h _ ⟨i, rfl⟩) fun χ =>
      ⟨fun i => χ ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩, by rintro _ ⟨i, rfl⟩; rfl⟩

/-- The line is an affine variety with the polynomials. -/
theorem isCoordinateRing_line : IsCoordinateRing (Algebra.adjoin ℂ {fun z : ℂ => z}) :=
  isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
    (fun _ _ h => h _ rfl) fun χ =>
      ⟨χ ⟨_, Algebra.subset_adjoin rfl⟩, by rintro _ rfl; rfl⟩

/-- A vector representation of one copy of the Borel subgroup is a space in the sense of the
category. -/
theorem vector_space_exists (k : Fin ℓ) :
    ∃ S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ,
      ∃ e : S.Point ≃ (Fin n → ℂ),
        (∀ (h : EquivGroup Unit n ℓ) z, e (h • z) = ((h.2.2.1 : ℂ) ^ 2)⁻¹ •
          Matrix.mulVec ((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (e z)) ∧
        ∀ i, (fun z => e z i) ∈ S.ring := by
  refine ⟨{ Point := VectorPoint n k
            ring := coordinates n
            variety := isCoordinateRing_coordinates
            regular_inv := fun _ _ => Algebra.mem_top
            regular_smul := fun a ha => ?_ }, Equiv.refl _, fun _ _ => rfl,
    fun i => show (fun v : Fin n → ℂ => v i) ∈ coordinates n from
      Algebra.subset_adjoin ⟨i, rfl⟩⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    let R := equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ
    have hl : (fun h : EquivGroup Unit n ℓ => (h.2.2.1 : ℂ)⁻¹) ∈ R :=
      Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hsum := Subalgebra.sum_mem (prodRing R (coordinates n)) fun j (_ : j ∈ Finset.univ) =>
      Subalgebra.mul_mem _
        (fst_mem_prodRing (R' := coordinates n) (Subalgebra.mul_mem R (pow_mem hl 2)
          (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩))))))
        (snd_mem_prodRing (R := R) (show (fun v : Fin n → ℂ => v j) ∈ coordinates n from
          Algebra.subset_adjoin ⟨j, rfl⟩))
    show (fun p : EquivGroup Unit n ℓ × (Fin n → ℂ) => ((p.1.2.2.1 : ℂ) ^ 2)⁻¹ *
      Matrix.mulVec ((p.1.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p.2 i) ∈
        prodRing R (coordinates n)
    convert hsum using 1
    funext p
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, inv_pow, mul_assoc]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The polynomial functions on a set of points of `ℂ^m`. -/
def polynomialFunctions {m : ℕ} (Z : Set (Fin m → ℂ)) : Subalgebra ℂ (Z → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i (z : Z) => (z : Fin m → ℂ) i)

/-- The common zeros of a set of polynomials. -/
def zeros {m : ℕ} (I : Set (MvPolynomial (Fin m) ℂ)) : Set (Fin m → ℂ) :=
  {z | ∀ P ∈ I, MvPolynomial.eval z P = 0}

/-- A coordinate of the points of a set in `ℂ^m`, as a polynomial function. -/
def coord {m : ℕ} (Z : Set (Fin m → ℂ)) (i : Fin m) : polynomialFunctions Z :=
  ⟨fun z => (z : Fin m → ℂ) i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

/-- Two characters of an algebra of functions agree once they do on generators. -/
theorem character_ext {P : Type} {R : Subalgebra ℂ (P → ℂ)} {s : Set (P → ℂ)}
    (hR : R = Algebra.adjoin ℂ s) {χ χ' : R →ₐ[ℂ] ℂ}
    (h : ∀ x (hx : x ∈ R), x ∈ s → χ ⟨x, hx⟩ = χ' ⟨x, hx⟩) (a : R) : χ a = χ' a := by
  subst hR
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x _ hx
  | algebraMap c => exact (χ.commutes c).trans (χ'.commutes c).symm
  | add x y hx hy h₁ h₂ =>
    exact (map_add χ ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans (map_add χ' ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | mul x y hx hy h₁ h₂ =>
    exact (map_mul χ ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) h₁ h₂).trans (map_mul χ' ⟨x, hx⟩ ⟨y, hy⟩).symm)

/-- The value at a point, as a character. -/
def evalChar {P : Type} (R : Subalgebra ℂ (P → ℂ)) (z : P) : R →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp R.val

/-- On the common zeros of polynomials every character of the polynomial functions is the value
at one of these points. -/
theorem character_zeros {m : ℕ} (I : Set (MvPolynomial (Fin m) ℂ))
    (χ : polynomialFunctions (zeros I) →ₐ[ℂ] ℂ) :
    ∃ z : zeros I, ∀ a, χ a = (a : zeros I → ℂ) z := by
  let p : Fin m → ℂ := fun i => χ (coord (zeros I) i)
  have hp : p ∈ zeros I := by
    intro P hP
    have h0 : MvPolynomial.aeval (coord (zeros I)) P = 0 := Subtype.ext (funext fun z => by
      have := MvPolynomial.comp_aeval (R := ℂ) (f := coord (zeros I))
        (evalChar (polynomialFunctions (zeros I)) z)
      have h := (DFunLike.congr_fun this P).trans (by simpa [evalChar, coord] using z.2 P hP)
      simpa [evalChar] using h)
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℂ) (f := coord (zeros I)) χ) P
    simp only [AlgHom.comp_apply, h0, map_zero] at h
    simpa [p] using h.symm
  refine ⟨⟨p, hp⟩, fun a => ?_⟩
  refine character_ext (χ' := evalChar _ ⟨p, hp⟩) rfl (fun x hx hs => ?_) a
  obtain ⟨i, rfl⟩ := hs
  rfl

/-- The common zeros of polynomials are an affine variety with the polynomial functions. -/
theorem isCoordinateRing_zeros {m : ℕ} (I : Set (MvPolynomial (Fin m) ℂ)) :
    IsCoordinateRing (polynomialFunctions (zeros I)) :=
  isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    (fun _ _ h => Subtype.ext (funext fun i => h _ ⟨i, rfl⟩)) fun χ => by
      obtain ⟨z, hz⟩ := character_zeros I χ
      exact ⟨z, fun f hf => hz ⟨f, Algebra.subset_adjoin hf⟩⟩

/-- An affine variety in `ℂ^m`, the common zeros of polynomials, with a regular action gives a space
whose points are those of the variety and whose functions are the polynomial ones. -/
theorem affine_variety_exists {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (hR₀ : IsAlgebraicGroup R₀) {m : ℕ} (I : Set (MvPolynomial (Fin m) ℂ))
    [MulAction (EquivGroup G n ℓ) (zeros I)]
    (hreg : ∀ i, (fun p : EquivGroup G n ℓ × zeros I => ((p.1 • p.2 : zeros I) : Fin m → ℂ) i) ∈
      prodRing (equivGroupRing R₀ n ℓ) (polynomialFunctions (zeros I))) :
    ∃ (S : BorelSpace G R₀ n ℓ) (e : S.Point ≃ zeros I),
      (∀ (h : EquivGroup G n ℓ) z, e (h • z) = h • e z) ∧
        ∀ a : zeros I → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ polynomialFunctions (zeros I) := by
  refine ⟨{ Point := zeros I
            ring := polynomialFunctions (zeros I)
            variety := isCoordinateRing_zeros I
            algebraic := hR₀.1
            regular_inv := hR₀.2
            regular_smul := fun a ha => ?_ }, Equiv.refl _, fun _ _ => rfl, fun _ => Iff.rfl⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hreg i
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- A translate of a regular function is regular. -/
theorem translate_mem {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) (h : EquivGroup G n ℓ) {a : S.Point → ℂ} (ha : a ∈ S.ring) :
    (fun z => a (h • z)) ∈ S.ring :=
  section_mem_of_mem_prodRing (S.regular_smul a ha) h

/-- If an orbit map is injective, then not every function on the points is regular for the action.
-/
theorem not_all_regular_of_injective_orbit {P : Type} [MulAction (EquivGroup Unit 2 1) P] (z : P)
    (hz : Function.Injective fun h : EquivGroup Unit 2 1 => h • z) :
    ¬ ∀ a : P → ℂ, (fun p : EquivGroup Unit 2 1 × P => a (p.1 • p.2)) ∈
      prodRing (equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1) ⊤ := by
  classical
  intro hall
  let r : Root 2 1 := ⟨0, 0, 1, by decide⟩
  obtain ⟨f, hfr, hf⟩ : ∃ f : EquivGroup Unit 2 1 → ℂ,
      f ∈ equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1 ∧
        ∀ h, f h = if h = 1 then 1 else 0 := by
    have hh := curry_mem_regularMaps (hall fun w => if w = z then 1 else 0)
    have := linearMap_comp_mem_regularMaps (LinearMap.proj z) hh
    exact ⟨_, regularMaps_complex.1 this, fun h => by
      simp [show h • z = z ↔ h = 1 from ⟨fun e => hz (by simpa using e), fun e => by simp [e]⟩]⟩
  have hp := comp_rootSubgroup_mem_polyRing (R₀ := (⊤ : Subalgebra ℂ (Unit → ℂ))) r 1 hfr
  obtain ⟨c, hc⟩ := exists_hasDerivAt_of_mem_polyRing hp 0
  have h1 : f (rootSubgroup (G := Unit) r (1 * 0)) = 1 := by simp [hf, rootSubgroup_zero]
  have h2 : ∀ t : ℂ, t ≠ 0 → f (rootSubgroup (G := Unit) r (1 * t)) = 0 := by
    intro t ht
    rw [hf, if_neg]
    intro e
    refine ht ?_
    have := congrArg (fun h : EquivGroup Unit 2 1 =>
      ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) e
    simpa [rootSubgroup, r, Matrix.transvection] using this
  have hlim := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  rw [h1] at hlim
  have h0 := tendsto_nhds_unique hlim
    (Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht => (h2 t ht).symm)
      tendsto_const_nhds)
  exact one_ne_zero h0

/-- On the group itself with all functions the action is not regular. -/
theorem all_functions_not_regular :
    ¬ ∀ a : EquivGroup Unit 2 1 → ℂ,
      (fun p : EquivGroup Unit 2 1 × EquivGroup Unit 2 1 => a (p.1 • p.2)) ∈
        prodRing (equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1) ⊤ :=
  not_all_regular_of_injective_orbit 1 fun g h e => by simpa using e

/-- Finitely many regular functions that generate and separate the points make a space a set of
points of `ℂ^m` with its polynomial functions, as in the source. -/
theorem embedding_of_generators {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) {m : ℕ} (f : Fin m → S.Point → ℂ)
    (hgen : S.ring = Algebra.adjoin ℂ (Set.range f))
    (hsep : ∀ z z', (∀ i, f i z = f i z') → z = z') :
    ∃ (Z : Set (Fin m → ℂ)) (e : S.Point ≃ Z),
      (∀ i z, (e z : Fin m → ℂ) i = f i z) ∧
        ∀ a : Z → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ polynomialFunctions Z := by
  let g : S.Point → Fin m → ℂ := fun z i => f i z
  have hg : Function.Injective g := fun z z' h => hsep z z' (congrFun h)
  let e := Equiv.ofInjective g hg
  refine ⟨Set.range g, e, fun _ _ => rfl, fun a => ?_⟩
  let φ : ((Set.range g) → ℂ) →ₐ[ℂ] (S.Point → ℂ) :=
    AlgHom.pi fun z => Pi.evalAlgHom ℂ (fun _ : Set.range g => ℂ) (e z)
  have hφ : Function.Injective φ := fun a b h => funext fun y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    exact congrFun h z
  have hmap : (polynomialFunctions (Set.range g)).map φ = S.ring := by
    rw [polynomialFunctions, AlgHom.map_adjoin, hgen, ← Set.range_comp]
    rfl
  show φ a ∈ S.ring ↔ _
  rw [← hmap]
  exact ⟨fun ⟨b, hb, hab⟩ => hφ hab ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- Each space is an affine variety with its polynomial functions: the common zeros of polynomials
in some `ℂ^m`. -/
theorem exists_affine_variety {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) :
    ∃ (m : ℕ) (I : Set (MvPolynomial (Fin m) ℂ)) (e : S.Point ≃ zeros I),
      ∀ a : zeros I → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ polynomialFunctions (zeros I) := by
  obtain ⟨s, hs⟩ := S.variety.1
  let f : Fin s.card → S.Point → ℂ := fun i => (s.equivFin.symm i : S.Point → ℂ)
  have hrange : Set.range f = (s : Set (S.Point → ℂ)) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2,
      fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp [f]⟩⟩
  have hgen : S.ring = Algebra.adjoin ℂ (Set.range f) := hs.symm.trans (by rw [hrange])
  have hmem : ∀ i, f i ∈ S.ring := fun i => hgen ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  have hsep' : ∀ z z', (∀ i, f i z = f i z') → z = z' := fun z z' h =>
    S.variety.2.1 (AlgHom.ext (character_ext hgen fun _ _ hx => by obtain ⟨i, rfl⟩ := hx; exact h i))
  obtain ⟨Z, e, he, hring⟩ := embedding_of_generators S f hgen hsep'
  let φ : MvPolynomial (Fin s.card) ℂ →ₐ[ℂ] S.ring :=
    MvPolynomial.aeval fun i => ⟨f i, hmem i⟩
  have hev : ∀ P z, (φ P : S.Point → ℂ) z = MvPolynomial.eval (fun i => f i z) P := fun P z => by
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℂ)
      (f := fun i => (⟨f i, hmem i⟩ : S.ring)) (evalChar S.ring z)) P
    simpa [evalChar, φ] using h
  let I : Set (MvPolynomial (Fin s.card) ℂ) := {P | φ P = 0}
  have hsurj : Function.Surjective φ := fun ⟨a, ha⟩ => by
    rw [hgen, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, hP⟩ := ha
    refine ⟨P, Subtype.ext (funext fun z => ?_)⟩
    rw [hev]
    refine Eq.trans ?_ (congrFun hP z)
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℂ) (f := f)
      (Pi.evalAlgHom ℂ (fun _ => ℂ) z)) P
    simpa using h.symm
  have hZ : Z = zeros I := by
    ext p
    constructor
    · intro hp P hP
      obtain ⟨z, hz⟩ := e.surjective ⟨p, hp⟩
      have : p = fun i => f i z := funext fun i => by rw [← he, hz]
      rw [this, ← hev, show φ P = 0 from hP]
      rfl
    · intro hp
      let χ : S.ring →ₐ[ℂ] ℂ :=
        (Ideal.Quotient.liftₐ (RingHom.ker φ) (MvPolynomial.aeval p) fun P hP => by
          simpa using hp P hP).comp
          (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom
      obtain ⟨z, hz⟩ := S.variety.2.2 χ
      have : (e z : Fin s.card → ℂ) = p := funext fun i => by
        rw [he, ← show χ ⟨f i, hmem i⟩ = f i z from (DFunLike.congr_fun hz _).symm]
        have hi : φ (MvPolynomial.X i) = ⟨f i, hmem i⟩ := by simp [φ]
        rw [← hi]
        simp only [χ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
        rw [show (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (φ (MvPolynomial.X i)) =
          Ideal.Quotient.mk _ (MvPolynomial.X i) from by
            rw [AlgEquiv.symm_apply_eq]; rfl]
        simp
      exact this ▸ (e z).2
  subst hZ
  exact ⟨s.card, I, e, hring⟩

/-- The regular functions tell the points apart: where only the constants are regular there is just
one point. -/
theorem subsingleton_of_ring_eq_bot {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) (h : S.ring = ⊥) : Subsingleton S.Point :=
  ⟨fun z z' => S.variety.2.1 (AlgHom.ext fun ⟨a, ha⟩ => by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (h ▸ ha)
    rfl)⟩

/-- Functions that correspond to those of a space are a coordinate ring. -/
theorem isCoordinateRing_of_equiv {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) {P : Type} {R : Subalgebra ℂ (P → ℂ)} (e : S.Point ≃ P)
    (h : ∀ a : P → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ R) : IsCoordinateRing R :=
  S.variety.restrict e.symm.injective (fun a => ⟨fun ha => ⟨_, (h a).2 ha, by simp⟩, by
    rintro ⟨b, hb, rfl⟩
    exact (h _).1 (by simpa using hb)⟩) fun z _ => ⟨e z, e.symm_apply_apply z⟩

/-- The points and the regular functions of spaces are those of the affine algebraic sets. -/
theorem exists_space_iff_affineAlgebraicSet {P : Type} (R : Subalgebra ℂ (P → ℂ)) :
    (∃ (S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ) (e : S.Point ≃ P),
        ∀ a : P → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ R) ↔
      ∃ (X : AffineAlgebraicSet.{0} ℂ) (e : X.Point ≃ P),
        ∀ a : P → ℂ, (fun x => a (e x)) ∈ X.regularFunctions ↔ a ∈ R := by
  constructor
  · rintro ⟨S, e, h⟩
    exact ⟨⟨S.Point, S.ring, S.variety.1, S.variety.2⟩, e, h⟩
  · rintro ⟨X, e, h⟩
    exact ⟨{
      Point := X.Point
      action := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      ring := X.regularFunctions
      variety := ⟨X.fg, X.bijective_eval⟩
      regular_inv := fun _ _ => Algebra.mem_top
      regular_smul := fun _ => snd_mem_prodRing }, e, h⟩

/-- The units, with the polynomials in their coordinate and its inverse, are algebraic. -/
theorem isAlgebraicMonoid_units : IsAlgebraicMonoid
    (Algebra.adjoin ℂ ({fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => (u : ℂ)⁻¹} : Set (ℂˣ → ℂ))) := by
  set R := Algebra.adjoin ℂ ({fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => (u : ℂ)⁻¹} : Set (ℂˣ → ℂ))
  have hu : (fun u : ℂˣ => (u : ℂ)) ∈ R := Algebra.subset_adjoin (Or.inl rfl)
  have hu' : (fun u : ℂˣ => (u : ℂ)⁻¹) ∈ R := Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨fun a ha => ?_, Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩,
    fun u v h => Units.ext (DFunLike.congr_fun h (⟨_, hu⟩ : R) :), fun χ => ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact mul_mem (fst_mem_prodRing hu) (snd_mem_prodRing hu)
      · convert mul_mem (fst_mem_prodRing (R' := R) hu') (snd_mem_prodRing (R := R) hu') using 1
        funext p
        simp [mul_comm]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · have h : χ ⟨_, hu⟩ * χ ⟨_, hu'⟩ = 1 := by
      rw [← map_mul, ← map_one χ]
      exact congrArg χ (Subtype.ext (funext fun u => by simp))
    refine ⟨Units.mkOfMulEqOne _ _ h, AlgHom.adjoin_ext ?_⟩
    rintro _ (rfl | rfl)
    · rfl
    · exact (eq_inv_of_mul_eq_one_right h).symm

/-- The units act on the line by multiplication: the functions of `G` are among those of the
acting group. -/
theorem units_act_on_line :
    ∃ S : BorelSpace ℂˣ
        (Algebra.adjoin ℂ ({fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => (u : ℂ)⁻¹} : Set (ℂˣ → ℂ))) 0 0,
      ∃ e : S.Point ≃ ℂ, (∀ (h : EquivGroup ℂˣ 0 0) z, e (h • z) = (h.1 : ℂ) * e z) ∧
        (fun z => e z) ∈ S.ring := by
  let R₀ := Algebra.adjoin ℂ ({fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => (u : ℂ)⁻¹} : Set (ℂˣ → ℂ))
  refine ⟨{
    Point := ℂ
    action :=
      { smul := fun h z => (h.1 : ℂ) * z
        one_smul := fun z => one_mul z
        mul_smul := fun g h z => mul_assoc (g.1 : ℂ) (h.1 : ℂ) z }
    ring := Algebra.adjoin ℂ {fun z : ℂ => z}
    variety := isCoordinateRing_line
    algebraic := isAlgebraicMonoid_units
    regular_inv := fun a ha => ?_
    regular_smul := fun a ha => ?_ }, Equiv.refl ℂ, fun _ _ => rfl,
    Algebra.subset_adjoin (Set.mem_singleton _)⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Algebra.subset_adjoin (Or.inr (funext fun u => Units.val_inv_eq_inv_val u))
      · exact Algebra.subset_adjoin (Or.inl (funext fun u => by simp))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := hx
      exact Subalgebra.mul_mem _
        (fst_mem_prodRing (a := fun h : EquivGroup ℂˣ 0 0 => (h.1 : ℂ))
          (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl
            ⟨fun u : ℂˣ => (u : ℂ), Algebra.subset_adjoin (Or.inl rfl), rfl⟩)))))
        (snd_mem_prodRing (b := fun z : ℂ => z) (Algebra.subset_adjoin (Set.mem_singleton _)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The source's space `𝔤 × (G × 𝔫)^ℓ`, with `G = GL n`, is a space: the points, the action of
`G × B^ℓ × T_sc` and the coordinates. -/
theorem configuration_space_exists :
    ∃ (S : BorelSpace (GL (Fin n) ℂ) (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n ℓ)
      (X : S.Point → Matrix (Fin n) (Fin n) ℂ) (g : Fin ℓ → S.Point → GL (Fin n) ℂ)
      (Y : Fin ℓ → S.Point → Matrix (Fin n) (Fin n) ℂ),
      (∀ k z i j, j ≤ i → Y k z i j = 0) ∧
      (∀ (X₀ : Matrix (Fin n) (Fin n) ℂ) (g₀ : Fin ℓ → GL (Fin n) ℂ)
          (Y₀ : Fin ℓ → Matrix (Fin n) (Fin n) ℂ), (∀ k i j, j ≤ i → Y₀ k i j = 0) →
        ∃! z, X z = X₀ ∧ (∀ k, g k z = g₀ k) ∧ ∀ k, Y k z = Y₀ k) ∧
      (∀ (h : GL (Fin n) ℂ) (b : Fin ℓ → borelSubgroup n) (c d : ℂˣ) (z z' : S.Point),
        z' = ((h, b, c, d) : EquivGroup (GL (Fin n) ℂ) n ℓ) • z →
          X z' = ((c : ℂ) ^ 2)⁻¹ • (h.val * X z * (h⁻¹).val) ∧
            (∀ k, g k z' = h * g k z * (b k : GL (Fin n) ℂ)⁻¹) ∧
            ∀ k, Y k z' = ((c : ℂ) ^ 2 * (d : ℂ) ^ 2) •
              ((b k : GL (Fin n) ℂ).val * Y k z * ((b k : GL (Fin n) ℂ)⁻¹).val)) ∧
      (∀ i j, (fun z => X z i j) ∈ S.ring) ∧
        ∀ k, (fun z => ((g k z).val.det)⁻¹) ∈ S.ring ∧
          ∀ i j, (fun z => (g k z).val i j) ∈ S.ring ∧ (fun z => Y k z i j) ∈ S.ring := by
  refine ⟨OblomkovRozansky.configurationSpace n ℓ, fun z => z.X, fun k z => z.g k,
    fun k z => z.Y k, fun k z => z.Y_strict k,
    fun X₀ g₀ Y₀ hY => ⟨⟨X₀, g₀, Y₀, hY⟩, ⟨rfl, fun _ => rfl, fun _ => rfl⟩,
      fun z hz => OblomkovRozansky.ConfigPoint.ext hz.1 (funext hz.2.1) (funext hz.2.2)⟩, ?_,
    OblomkovRozansky.X_mem_configRing, fun k => ⟨OblomkovRozansky.detInv_mem_configRing k,
      fun i j => ⟨OblomkovRozansky.g_mem_configRing k i j,
        OblomkovRozansky.Y_mem_configRing k i j⟩⟩⟩
  rintro h b c d z _ rfl
  exact ⟨(OblomkovRozansky.smul_X (h, b, c, d) z).trans (by simp), fun _ => rfl,
    fun k => (OblomkovRozansky.smul_Y (h, b, c, d) z k).trans (by simp)⟩

/-- The source's potential is a regular function on `𝔤 × (G × 𝔫)²`, invariant under `G × B²` and of
weight `μ²` for `(λ, μ)` in `T_sc`. -/
theorem potential_mem_and_weight :
    OblomkovRozansky.potential n ∈ (OblomkovRozansky.configurationSpace n 2).ring ∧
      ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (OblomkovRozansky.configurationSpace n 2).Point),
        OblomkovRozansky.potential n (h • z) =
          (h.2.2.2 : ℂ) ^ 2 * OblomkovRozansky.potential n z :=
  ⟨OblomkovRozansky.potential_mem n, OblomkovRozansky.potential_smul⟩

open OblomkovRozansky in
/-- The maps `π₁₂, π₂₃, π₁₃ : 𝒳_3 → 𝒳_2` that keep two of the three copies are regular and
equivariant along the projections of the groups, and `π₁₂* W + π₂₃* W = π₁₃* W`. -/
theorem configuration_space_projections (n : ℕ) :
    ∃ π : Fin 3 → Fin 3 → (configurationSpace n 3).Point → (configurationSpace n 2).Point,
      (∀ i j z, (π i j z).X = z.X ∧ (π i j z).g = ![z.g i, z.g j] ∧
        (π i j z).Y = ![z.Y i, z.Y j]) ∧
      (∀ i j (h : EquivGroup (GL (Fin n) ℂ) n 3) z, π i j (h • z) =
        ((h.1, ![h.2.1 i, h.2.1 j], h.2.2) : EquivGroup (GL (Fin n) ℂ) n 2) • π i j z) ∧
      (∀ i j, ∀ a ∈ (configurationSpace n 2).ring,
        (fun z => a (π i j z)) ∈ (configurationSpace n 3).ring) ∧
      ∀ z, potential n (π 0 1 z) + potential n (π 1 2 z) = potential n (π 0 2 z) := by
  refine ⟨fun i j z => ⟨z.X, fun k => z.g (![i, j] k), fun k => z.Y (![i, j] k),
    fun k => z.Y_strict _⟩, fun i j z => ⟨rfl, ?_, ?_⟩, fun i j h z => ?_, fun i j a ha => ?_,
    fun z => ?_⟩
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl
  · refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;> rfl
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
      · exact X_mem_configRing q.1 q.2
      · exact g_mem_configRing _ q.2.1 q.2.2
      · exact detInv_mem_configRing _
      · exact Y_mem_configRing _ q.2.1 q.2.2
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · let A : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun k => (z.g k).val * z.Y k * ((z.g k)⁻¹).val
    show Matrix.trace (z.X * (A 0 - A 1)) + Matrix.trace (z.X * (A 1 - A 2)) =
      Matrix.trace (z.X * (A 0 - A 2))
    rw [← Matrix.trace_add, ← mul_add, sub_add_sub_cancel]

/-- The roots are the positions above the diagonal, `n (n - 1) / 2` in each copy. -/
theorem card_root_three_two : Fintype.card (Root 3 2) = 6 := by
  decide

/-- There are `n (n - 1) / 2` roots in each of the `ℓ` copies. -/
theorem card_root (n ℓ : ℕ) : Fintype.card (Root n ℓ) = ℓ * n.choose 2 := by
  classical
  have e : Root n ℓ ≃ Fin ℓ × {s : Finset (Fin n) // s.card = 2} :=
    { toFun := fun a => (a.copy, ⟨{a.row, a.col}, Finset.card_pair a.row_lt_col.ne⟩)
      invFun := fun p =>
        { copy := p.1
          row := p.2.1.min' (Finset.card_pos.1 (by simp [p.2.2]))
          col := p.2.1.max' (Finset.card_pos.1 (by simp [p.2.2]))
          row_lt_col := p.2.1.min'_lt_max'_of_card (by simp [p.2.2]) }
      left_inv := fun a => by
        refine Root.ext rfl ?_ ?_ <;> simp [a.row_lt_col.le]
      right_inv := fun p => by
        obtain ⟨k, s, hs⟩ := p
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
        refine Prod.ext rfl (Subtype.ext ?_)
        rcases hij.lt_or_gt with h | h <;> simp [h.le, Finset.pair_comm] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset_len,
    Fintype.card_fin]

/-- The roots are ordered by copy, then row, then column. -/
theorem root_lt_values :
    (⟨0, 0, 1, by decide⟩ : Root 3 2) < ⟨0, 0, 2, by decide⟩ ∧
      (⟨0, 0, 2, by decide⟩ : Root 3 2) < ⟨0, 1, 2, by decide⟩ ∧
        (⟨0, 1, 2, by decide⟩ : Root 3 2) < ⟨1, 0, 1, by decide⟩ := by
  decide

/-- A family of `ℓ` strictly upper triangular matrices has one coefficient at each root, and these
determine it. -/
theorem existsUnique_upper_matrices (c : Root n ℓ → ℂ) :
    ∃! Y : Fin ℓ → Matrix (Fin n) (Fin n) ℂ,
      (∀ k i j, j ≤ i → Y k i j = 0) ∧ ∀ a : Root n ℓ, Y a.copy a.row a.col = c a := by
  refine ⟨fun k i j => if h : i < j then c ⟨k, i, j, h⟩ else 0,
    ⟨fun k i j h => dif_neg h.not_gt, fun a => dif_pos a.row_lt_col⟩, fun Y hY => ?_⟩
  funext k i j
  by_cases h : i < j
  · simpa [h] using hY.2 ⟨k, i, j, h⟩
  · simpa [h] using hY.1 k i j (not_lt.1 h)

/-- The one-parameter subgroups of the roots generate the `ℓ` copies of the unipotent radical: the
families of upper triangular matrices with `1` on the diagonal. -/
theorem mem_closure_rootSubgroup_iff {G : Type} [Group G] (h : EquivGroup G n ℓ) :
    h ∈ Subgroup.closure (Set.range fun p : Root n ℓ × ℂ => rootSubgroup (G := G) p.1 p.2) ↔
      h.1 = 1 ∧ h.2.2 = 1 ∧
        ∀ k i, ((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i = 1 := by
  classical
  have hdiag : ∀ (a : Root n ℓ) (t : ℂ) (k : Fin ℓ) (i : Fin n),
      (((rootSubgroup (G := G) a t).2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i = 1 := by
    intro a t k i
    by_cases hk : k = a.copy
    · subst hk
      simp only [rootSubgroup, Function.update_self, coe_borelTransvection, Matrix.transvection,
        Matrix.add_apply, Matrix.one_apply_eq, add_eq_left]
      exact Matrix.single_apply_of_ne _ _ _ _ _ fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
    · simp [rootSubgroup, Function.update_of_ne hk]
  constructor
  · intro hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨a, t⟩, rfl⟩ := hx
      exact ⟨rfl, rfl, hdiag a t⟩
    | one => simp
    | mul x y _ _ hx hy =>
      refine ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], fun k i => ?_⟩
      rw [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, borel_diag_mul, hx.2.2, hy.2.2, one_mul]
    | inv x _ hx =>
      refine ⟨by simp [hx.1], by simp [hx.2.1], fun k i => ?_⟩
      have := borel_diag_mul_inv (x.2.1 k) i
      rwa [hx.2.2, one_mul] at this
  · rintro ⟨h1, h2, h3⟩
    let coeff (h : EquivGroup G n ℓ) (a : Root n ℓ) : ℂ :=
      ((h.2.1 a.copy : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a.row a.col
    obtain ⟨m, hm⟩ : ∃ m, (Finset.univ.filter fun a => coeff h a ≠ 0).card = m := ⟨_, rfl⟩
    induction m generalizing h with
    | zero =>
      suffices h = 1 from this ▸ one_mem _
      refine Prod.ext h1 (Prod.ext (funext fun k => Subtype.ext (Units.ext ?_)) h2)
      ext i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hm)
          (Finset.mem_univ ⟨k, i, j, hij⟩)
        simpa [coeff, Matrix.one_apply_ne hij.ne] using this
      · simpa using h3 k i
      · simpa [Matrix.one_apply_ne hij.ne'] using (h.2.1 k).2 hij
    | succ m ih =>
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun a : Root n ℓ => a.col)
        (Finset.card_pos.1 (m.succ_pos.trans_eq hm.symm))
      have hentry : ∀ b, coeff (rootSubgroup a (-coeff h a) * h) b =
          if b = a then 0 else coeff h b := by
        rintro ⟨k, i, j, hij⟩
        by_cases hk : k = a.copy
        · subst hk
          simp only [coeff, rootSubgroup, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply,
            Function.update_self, Subgroup.coe_mul, Units.val_mul, coe_borelTransvection]
          by_cases hi : i = a.row
          · subst hi
            rw [Matrix.transvection_mul_apply_same]
            rcases lt_trichotomy j a.col with hj | rfl | hj
            · rw [if_neg fun e => hj.ne (congrArg Root.col e),
                show ((h.2.1 a.copy : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a.col j = 0 from
                  (h.2.1 a.copy).2 hj, mul_zero, add_zero]
            · rw [if_pos rfl, h3, mul_one, add_neg_cancel]
            · have h0 : coeff h ⟨a.copy, a.col, j, hj⟩ = 0 := by
                by_contra hne
                exact (hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)).not_gt hj
              rw [if_neg fun e => hj.ne' (congrArg Root.col e),
                show ((h.2.1 a.copy : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a.col j = 0 from h0,
                mul_zero, add_zero]
          · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi,
              if_neg fun e => hi (congrArg Root.row e)]
        · rw [if_neg fun e => hk (congrArg Root.copy e)]
          simp [coeff, rootSubgroup, Function.update_of_ne hk]
      have h' := ih (rootSubgroup a (-coeff h a) * h) (by simp [rootSubgroup, h1])
        (by simp [rootSubgroup, h2]) (fun k i => by
          rw [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, borel_diag_mul, h3, hdiag, mul_one]) (by
          rw [show (Finset.univ.filter fun b => coeff (rootSubgroup a (-coeff h a) * h) b ≠ 0) =
              (Finset.univ.filter fun b => coeff h b ≠ 0).erase a by
                ext b
                rw [Finset.mem_filter, hentry]
                by_cases hb : b = a <;> simp [hb], Finset.card_erase_of_mem ha, hm,
            Nat.add_sub_cancel])
      exact (Subgroup.mul_mem_cancel_left _ (Subgroup.subset_closure
        (Set.mem_range_self (a, -coeff h a)))).1 h'

/-- The torus acts on the one-parameter subgroup of a root through that root: conjugation by a
family of diagonal matrices multiplies the parameter by the entry at the row over the entry at the
column. -/
theorem conj_rootSubgroup {G : Type} [Group G] (s : StrongGroup G n ℓ) (a : Root n ℓ) (t : ℂ) :
    strongIncl G n ℓ s * rootSubgroup a t * (strongIncl G n ℓ s)⁻¹ =
      rootSubgroup a ((s.2.1 a.copy a.row / s.2.1 a.copy a.col : ℂˣ) * t) := by
  refine Prod.ext (by simp [rootSubgroup]) (Prod.ext (funext fun k => ?_) (by simp [rootSubgroup]))
  by_cases hk : k = a.copy
  · subst hk
    refine mul_inv_eq_of_eq_mul (Subtype.ext (Units.ext ?_))
    ext i j
    have h1 : (s.2.1 a.copy i : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j =
        (1 : Matrix (Fin n) (Fin n) ℂ) i j * s.2.1 a.copy j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simp only [strongIncl, rootSubgroup, Matrix.transvection, Matrix.single_apply, mul_add, add_mul,
      Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Function.update_self, MonoidHom.coe_mk,
      OneHom.coe_mk, Subgroup.coe_mul, Units.val_mul, coe_borelDiag, coe_borelTransvection,
      Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Units.val_div_eq_div_val, h1]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      field_simp
    · simp
  · simp [rootSubgroup, strongIncl, Function.update_of_ne hk]

/-- An odd generator has the inverse weight of its root and degree `t⁻¹`. -/
theorem rootWeight_value :
    rootWeight Unit (⟨0, 0, 1, by decide⟩ : Root 2 1)
      (((), fun _ i => if i = 0 then Units.mk0 2 two_ne_zero else Units.mk0 3 three_ne_zero,
        (1, Units.mk0 5 (by norm_num))) : StrongGroup Unit 2 1) =
      Units.mk0 (3 / 2 / 5) (by norm_num) := by
  refine Units.ext ?_
  simp [rootWeight]
  norm_num

/-- The regular functions of the group must be closed under inversion: the units with the
polynomials in their coordinate, without the inverse coordinate, act on no space. -/
theorem isEmpty_borelSpace_polynomial :
    IsEmpty (BorelSpace ℂˣ (Algebra.adjoin ℂ {fun z : ℂˣ => (z : ℂ)}) n ℓ) := by
  refine ⟨fun S => ?_⟩
  have h := S.regular_inv _ (Algebra.subset_adjoin (Set.mem_singleton fun z : ℂˣ => (z : ℂ)))
  obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℂ _).le h
  have hz : ∀ z : ℂ, z ≠ 0 → (Polynomial.X * p - 1).IsRoot z := by
    intro z hz
    have := congrFun hp (Units.mk0 z hz)
    simp [Polynomial.aeval_fn_apply] at this
    simp [this, hz]
  have h0 : (Polynomial.X * p - 1 : Polynomial ℂ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz0 =>
        hz z (by simpa using hz0))
  simpa using congrArg (Polynomial.eval (0 : ℂ)) h0

/-- The regular functions of the group must tell its elements apart: the units with the constants
act on no space. -/
theorem isEmpty_borelSpace_constants :
    IsEmpty (BorelSpace ℂˣ (⊥ : Subalgebra ℂ (ℂˣ → ℂ)) n ℓ) := by
  refine ⟨fun S => ?_⟩
  have h : (-1 : ℂˣ) = 1 := S.algebraic.2.2.1 (AlgHom.ext fun ⟨_, a, ha⟩ => by subst ha; rfl)
  simp [Units.ext_iff, neg_eq_iff_add_eq_zero] at h

/-- The characters of the regular functions must be elements of the group: the integers with the
polynomials in one variable act on no space. -/
theorem isEmpty_borelSpace_integers : IsEmpty (BorelSpace (Multiplicative ℤ)
    (Algebra.adjoin ℂ {fun k : Multiplicative ℤ => (k.toAdd : ℂ)}) n ℓ) := by
  refine ⟨fun S => ?_⟩
  let φ : Polynomial ℂ →ₐ[ℂ] (Multiplicative ℤ → ℂ) := Polynomial.aeval fun k => (k.toAdd : ℂ)
  have hev (p k) : φ p k = p.eval (k.toAdd : ℂ) := by
    rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval]
  have hφ : Function.Injective φ := fun p q h => Polynomial.eq_of_infinite_eval_eq p q
    ((Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono (by
      rintro _ ⟨k, rfl⟩
      exact (hev p (.ofAdd k)).symm.trans ((congrFun h _).trans (hev q _))))
  let e := (AlgEquiv.ofInjective φ hφ).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ _).symm)
  obtain ⟨k, hk⟩ := S.algebraic.2.2.2 ((Polynomial.aeval (1 / 2 : ℂ)).comp e.symm.toAlgHom)
  have h : (φ .X : Multiplicative ℤ → ℂ) k = Polynomial.aeval (1 / 2 : ℂ) (e.symm (e .X)) :=
    DFunLike.congr_fun hk (e .X)
  rw [hev, e.symm_apply_apply, Polynomial.eval_X, Polynomial.aeval_X, eq_div_iff two_ne_zero] at h
  have : k.toAdd * 2 = 1 := by exact_mod_cast h
  omega

/-- The product of the group must be regular.  In the coordinate of the complex numbers that
exchanges `1` with `2` and `-1` with `-2` their sum is no polynomial, so with the polynomials in it
they act on no space. -/
theorem isEmpty_borelSpace_swap : IsEmpty (BorelSpace (Multiplicative ℂ) (Algebra.adjoin ℂ
    {fun z : Multiplicative ℂ => Equiv.swap (-1) (-2) (Equiv.swap 1 2 z.toAdd)}) n ℓ) := by
  refine ⟨fun S => ?_⟩
  let c (z : ℂ) : ℂ := Equiv.swap (-1) (-2) (Equiv.swap 1 2 z)
  have h := section_mem_of_mem_prodRing (S.algebraic.1 _ (Algebra.subset_adjoin rfl))
    (Multiplicative.ofAdd 1)
  obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℂ _).le h
  have hp' (z : ℂ) : p.eval (c z) = c (1 + z) := by
    rw [← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_fn_apply]
    exact congrFun hp (.ofAdd z)
  have hc (k : ℕ) : c (k + 3 : ℕ) = (k + 3 : ℕ) := by
    have h1 (m : ℤ) (hm : m < 3) : ((k + 3 : ℕ) : ℂ) ≠ m := by
      intro h
      have : ((k + 3 : ℕ) : ℤ) = m := by exact_mod_cast h
      omega
    refine (congrArg _ (Equiv.swap_apply_of_ne_of_ne ?_ ?_)).trans
      (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
    · simpa using h1 1 (by norm_num)
    · simpa using h1 2 (by norm_num)
    · simpa using h1 (-1) (by norm_num)
    · simpa using h1 (-2) (by norm_num)
  have h0 : p = .X + 1 := Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective (f := fun k : ℕ => ((k + 3 : ℕ) : ℂ)) fun k l h => by
      simpa using h).mono (by
        rintro _ ⟨k, rfl⟩
        have := hp' (k + 3 : ℕ)
        rw [hc, show (1 + (k + 3 : ℕ) : ℂ) = ((k + 1) + 3 : ℕ) by push_cast; ring, hc] at this
        refine this.trans ?_
        simp
        ring))
  have h1 := hp' 1
  norm_num [h0, c, Equiv.swap_apply_def] at h1

/-- The polynomials in the entries of a sequence are not finitely generated. -/
theorem not_fg_sequences : ¬ (Algebra.adjoin ℂ (Set.range fun i (x : ℕ → ℂ) => x i)).FG := by
  rintro ⟨t, ht⟩
  let D (N : ℕ) : Subalgebra ℂ ((ℕ → ℂ) → ℂ) :=
    { carrier := {f | ∀ x y, (∀ i < N, x i = y i) → f x = f y}
      mul_mem' := fun ha hb x y h => congrArg₂ (· * ·) (ha x y h) (hb x y h)
      add_mem' := fun ha hb x y h => congrArg₂ (· + ·) (ha x y h) (hb x y h)
      algebraMap_mem' := fun _ _ _ _ => rfl }
  have hD : Monotone D := fun M N hMN f hf x y h => hf x y fun i hi => h i (hi.trans_le hMN)
  have hle : ∀ f ∈ t, ∃ N, f ∈ D N := fun f hf => by
    replace hf := ht.le (Algebra.subset_adjoin hf)
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i + 1, fun x y h => h i i.lt_succ_self⟩
    | algebraMap c => exact ⟨0, Subalgebra.algebraMap_mem _ c⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨M, hM⟩, N, hN⟩ := hx, hy
      exact ⟨max M N, add_mem (hD (le_max_left _ _) hM) (hD (le_max_right _ _) hN)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨M, hM⟩, N, hN⟩ := hx, hy
      exact ⟨max M N, mul_mem (hD (le_max_left _ _) hM) (hD (le_max_right _ _) hN)⟩
  choose! N hN using hle
  have h := (ht.ge.trans (Algebra.adjoin_le fun f hf => hD (Finset.le_sup hf) (hN f hf)))
    (Algebra.subset_adjoin ⟨t.sup N, rfl⟩) 0 (Pi.single (t.sup N) 1) fun i hi => by simp [hi.ne]
  simp at h

/-- The regular functions of the group must be finitely generated: the sequences with the
polynomials in their entries act on no space. -/
theorem isEmpty_borelSpace_sequences : IsEmpty (BorelSpace (Multiplicative (ℕ → ℂ))
    (Algebra.adjoin ℂ (Set.range fun i (x : Multiplicative (ℕ → ℂ)) => x.toAdd i)) n ℓ) :=
  ⟨fun S => not_fg_sequences S.algebraic.2.1⟩

/-- The regular functions of a space are finitely generated too: the sequences with the polynomials
in their entries are no space. -/
theorem not_exists_space_sequences {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} :
    ¬ ∃ (S : BorelSpace G R₀ n ℓ) (e : S.Point ≃ (ℕ → ℂ)), ∀ a : (ℕ → ℂ) → ℂ,
      (fun z => a (e z)) ∈ S.ring ↔ a ∈ Algebra.adjoin ℂ (Set.range fun i (x : ℕ → ℂ) => x i) :=
  fun ⟨S, e, h⟩ => not_fg_sequences (isCoordinateRing_of_equiv S e h).1

/-- The units do not act on the line through their complex conjugates: conjugation is no regular
function on them. -/
theorem conjugate_units_not_on_line :
    ¬ ∃ S : BorelSpace ℂˣ
        (Algebra.adjoin ℂ ({fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => (u : ℂ)⁻¹} : Set (ℂˣ → ℂ))) 0 0,
      ∃ e : S.Point ≃ ℂ, (∀ (h : EquivGroup ℂˣ 0 0) z, e (h • z) = star (h.1 : ℂ) * e z) ∧
        (fun z => e z) ∈ S.ring := by
  rintro ⟨S, e, he, hS⟩
  let R₀ := Algebra.adjoin ℂ ({fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => (u : ℂ)⁻¹} : Set (ℂˣ → ℂ))
  have hR₀ : ∀ f ∈ R₀, ∃ (N : ℕ) (p : Polynomial ℂ),
      ∀ u : ℂˣ, f u * (u : ℂ) ^ N = p.eval (u : ℂ) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨0, .X, by simp⟩
      · exact ⟨1, 1, by simp⟩
    | algebraMap c => exact ⟨0, .C c, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, p, hp⟩ := hx
      obtain ⟨M, q, hq⟩ := hy
      refine ⟨N + M, p * .X ^ M + q * .X ^ N, fun u => ?_⟩
      simp only [Pi.add_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, ← hp, ← hq]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨N, p, hp⟩ := hx
      obtain ⟨M, q, hq⟩ := hy
      refine ⟨N + M, p * q, fun u => ?_⟩
      simp only [Pi.mul_apply, Polynomial.eval_mul, ← hp, ← hq]
      ring
  have hmem : ∀ f ∈ equivGroupRing R₀ 0 0, (fun u : ℂˣ => f (u, 1, 1)) ∈ R₀ := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, ha, rfl⟩ | ⟨⟨k, _⟩, rfl⟩) | ⟨⟨k, _⟩, rfl⟩) | hx
      · exact ha
      · exact k.elim0
      · exact k.elim0
      · have : (fun u : ℂˣ => x (u, 1, 1)) = 1 := by
          rcases hx with rfl | rfl | rfl | rfl <;> funext u <;> simp
        exact this ▸ Subalgebra.one_mem _
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  obtain ⟨N, p, hp⟩ := hR₀ _ (hmem _ (regularMaps_complex.1 (linearMap_comp_mem_regularMaps
    (LinearMap.proj (e.symm 1)) (curry_mem_regularMaps (S.regular_smul _ hS)))))
  have hp' : ∀ z : ℂ, z ≠ 0 → star z * z ^ N = p.eval z := fun z hz => by
    have h := hp (Units.mk0 z hz)
    simp only [LinearMap.proj_apply, he, Equiv.apply_symm_apply, mul_one] at h
    exact h
  have h : p = .X ^ (N + 1) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (((Set.infinite_range_of_injective
      Nat.cast_injective).sdiff (Set.finite_singleton (0 : ℂ))).mono ?_)
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    simpa [pow_succ'] using (hp' k hk).symm
  simpa [h, pow_succ', neg_eq_iff_add_eq_zero, Complex.ext_iff] using
    hp' .I Complex.I_ne_zero

/-- A regular function on a product, composed with two maps along which regular functions pull
back, is regular. -/
theorem comp_mem_of_mem_prodRing {X Z Y : Type*} {R : Subalgebra ℂ (Z → ℂ)}
    {R' : Subalgebra ℂ (Y → ℂ)} {T : Subalgebra ℂ (X → ℂ)} {φ : X → Z} {ψ : X → Y}
    (hφ : ∀ a ∈ R, (fun x => a (φ x)) ∈ T) (hψ : ∀ b ∈ R', (fun x => b (ψ x)) ∈ T)
    {f : Z × Y → ℂ} (hf : f ∈ prodRing R R') : (fun x => f (φ x, ψ x)) ∈ T := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hφ a ha
    · exact hψ b hb
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The group `G × B^ℓ × T_sc` that acts on a space is an affine algebraic group: an affine
algebraic set whose product and inversion are regular. -/
theorem acting_group_algebraic {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) :
    ∃ (X : AffineAlgebraicSet.{0} ℂ) (e : EquivGroup G n ℓ ≃ X.Point),
      (∀ a, a ∈ X.regularFunctions ↔ (fun h => a (e h)) ∈ equivGroupRing R₀ n ℓ) ∧
      (∀ a ∈ X.regularFunctions,
        (fun p : X.Point × X.Point => a (e (e.symm p.1 * e.symm p.2))) ∈
          prodRing X.regularFunctions X.regularFunctions) ∧
      ∀ a ∈ X.regularFunctions, (fun x => a (e (e.symm x)⁻¹)) ∈ X.regularFunctions := by
  have h := isAlgebraicMonoid_equivGroupRing (n := n) (ℓ := ℓ) S.algebraic
  let X : AffineAlgebraicSet.{0} ℂ := ⟨EquivGroup G n ℓ, _, h.2.1, h.2.2⟩
  exact ⟨X, Equiv.refl _, fun _ => Iff.rfl, h.1, fun _ => inv_mem_equivGroupRing S.regular_inv⟩

open Topology in
/-- A linear algebraic group, a Zariski closed subgroup of `GL m` with the restrictions of the
regular functions, acts on itself by multiplication. -/
theorem linear_algebraic_group_acts {m : ℕ} (H : Subgroup (GL (Fin m) ℂ))
    (hH : IsClosed[LinearAlgebraicGroup.zariskiTopology (Fin m) ℂ] (H : Set (GL (Fin m) ℂ))) :
    ∃ (R : Subalgebra ℂ (H → ℂ)) (S : BorelSpace H R n ℓ) (e : S.Point ≃ H),
      (∀ a, a ∈ R ↔ ∃ b ∈ LinearAlgebraicGroup.regularFunctions (Fin m) ℂ, ∀ h : H, a h = b h) ∧
      (∀ (h : EquivGroup H n ℓ) z, e (h • z) = h.1 * e z) ∧
        ∀ a : H → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ R := by
  let R := (LinearAlgebraicGroup.regularFunctions (Fin m) ℂ).map (pullFunctions H.subtype)
  have hR : IsAlgebraicMonoid R :=
    (isAlgebraicMonoid_regularFunctions m).restrict Subtype.val_injective fun g hg => by
      obtain ⟨T, hT⟩ := (AlgebraicSet.isClosed_iff _ _).1 hH
      exact ⟨⟨g, hT.ge fun f hf => hg f.1 f.2 fun h => hT.le h.2 f hf⟩, rfl⟩
  refine ⟨R,
    { Point := H
      action := MulAction.compHom H (MonoidHom.fst H _)
      ring := R
      variety := hR.2
      algebraic := hR
      regular_inv := ?_
      regular_smul := fun a ha => prodRing_comp_map Prod.fst id
        (fun b hb => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨b, hb, rfl⟩))))
        (fun _ hb => hb) (hR.1 a ha) }, Equiv.refl H, fun a => ?_, fun _ _ => rfl, fun _ => Iff.rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, OblomkovRozansky.regularFunctions_inv_mem ha, rfl⟩
  · exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, fun x => (congrFun h x).symm⟩,
      fun ⟨b, hb, h⟩ => ⟨b, hb, funext fun x => (h x).symm⟩⟩

/-- An open subset of a variety with the restricted functions is no space in general: on the plane
without its origin the value at the origin is a character that is the value at no point. -/
theorem punctured_plane_no_space {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} :
    ¬ ∃ (S : BorelSpace G R₀ n ℓ) (e : S.Point ≃ {v : Fin 2 → ℂ // v ≠ 0}),
      ∀ a : {v : Fin 2 → ℂ // v ≠ 0} → ℂ, (fun z => a (e z)) ∈ S.ring ↔
        a ∈ Algebra.adjoin ℂ (Set.range fun i (v : {v : Fin 2 → ℂ // v ≠ 0}) => v.1 i) := by
  rintro ⟨S, e, h⟩
  let Z : Set (Fin 2 → ℂ) := {v | v ≠ 0}
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] polynomialFunctions Z :=
    MvPolynomial.aeval (coord Z)
  have hev : ∀ P (z : Z), (φ P : Z → ℂ) z = MvPolynomial.eval z.1 P := fun P z => by
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℂ) (f := coord Z)
      (evalChar (polynomialFunctions Z) z)) P
    simpa [evalChar, coord, φ] using h
  have hinj : Function.Injective φ := fun P Q h => by
    refine MvPolynomial.funext_set (fun _ => {(0 : ℂ)}ᶜ)
      (fun _ => (Set.finite_singleton _).infinite_compl) fun x hx => ?_
    have hxZ : x ∈ Z := fun e => (hx 0 trivial : x 0 ≠ 0) (congrFun e 0)
    rw [← hev P ⟨x, hxZ⟩, ← hev Q ⟨x, hxZ⟩, h]
  have hsurj : Function.Surjective φ := fun ⟨a, ha⟩ => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, by simp [φ, coord]⟩
    | algebraMap c => exact ⟨algebraMap ℂ _ c, by simp; rfl⟩
    | add x y hx hy h₁ h₂ =>
      obtain ⟨P, hP⟩ := h₁
      obtain ⟨Q, hQ⟩ := h₂
      exact ⟨P + Q, by rw [map_add, hP, hQ]; rfl⟩
    | mul x y hx hy h₁ h₂ =>
      obtain ⟨P, hP⟩ := h₁
      obtain ⟨Q, hQ⟩ := h₂
      exact ⟨P * Q, by rw [map_mul, hP, hQ]; rfl⟩
  let χ : polynomialFunctions Z →ₐ[ℂ] ℂ :=
    (MvPolynomial.aeval (0 : Fin 2 → ℂ)).comp (AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm.toAlgHom
  obtain ⟨z, hz⟩ := (isCoordinateRing_of_equiv S e h).2.2 χ
  refine z.2 (funext fun i => ?_)
  have h : (φ (MvPolynomial.X i) : Z → ℂ) z = χ (φ (MvPolynomial.X i)) := DFunLike.congr_fun hz _
  have hs : (AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm (φ (MvPolynomial.X i)) =
      MvPolynomial.X i := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  have hl : χ (φ (MvPolynomial.X i)) = 0 := by
    show MvPolynomial.aeval (0 : Fin 2 → ℂ) _ = 0
    erw [hs]
    simp
  rw [hl] at h
  simpa [φ, coord] using h

/-- The functions of the acting group include the inverses of the diagonal entries: `B`, of rank
one, acts on the line through the inverse of its entry. -/
theorem borel_line_exists :
    ∃ S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 1,
      ∃ e : S.Point ≃ ℂ, (∀ (h : EquivGroup Unit 1 1) z,
          e (h • z) = ((h.2.1 0 : GL (Fin 1) ℂ).val 0 0)⁻¹ * e z) ∧
        (fun z => e z) ∈ S.ring := by
  refine ⟨{
    Point := ℂ
    action :=
      { smul := fun h z => ((h.2.1 0 : GL (Fin 1) ℂ).val 0 0)⁻¹ * z
        one_smul := fun z => by
          show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0)⁻¹ * z = z
          simp
        mul_smul := fun g h z => by
          show (((g.2.1 0 : GL (Fin 1) ℂ).val * (h.2.1 0 : GL (Fin 1) ℂ).val) 0 0)⁻¹ * z =
            ((g.2.1 0 : GL (Fin 1) ℂ).val 0 0)⁻¹ * (((h.2.1 0 : GL (Fin 1) ℂ).val 0 0)⁻¹ * z)
          simp [Matrix.mul_apply, mul_comm, mul_left_comm] }
    ring := Algebra.adjoin ℂ {fun z : ℂ => z}
    variety := isCoordinateRing_line
    regular_inv := fun _ _ => Algebra.mem_top
    regular_smul := fun a ha => ?_ }, Equiv.refl ℂ, fun _ _ => rfl,
    Algebra.subset_adjoin (Set.mem_singleton _)⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := hx
    exact Subalgebra.mul_mem _
      (fst_mem_prodRing (a := fun h : EquivGroup Unit 1 1 =>
          ((h.2.1 0 : GL (Fin 1) ℂ).val 0 0)⁻¹)
        (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, 0), rfl⟩))))
      (snd_mem_prodRing (b := fun z : ℂ => z) (Algebra.subset_adjoin (Set.mem_singleton _)))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The second factor of `T_sc` acts too, through the inverse of its coordinate. -/
theorem second_factor_line_exists :
    ∃ S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0,
      ∃ e : S.Point ≃ ℂ, (∀ (h : EquivGroup Unit 0 0) z,
          e (h • z) = (h.2.2.2 : ℂ)⁻¹ * e z) ∧
        (fun z => e z) ∈ S.ring := by
  refine ⟨{
    Point := ℂ
    action :=
      { smul := fun h z => (h.2.2.2 : ℂ)⁻¹ * z
        one_smul := fun z => by
          show ((1 : ℂˣ) : ℂ)⁻¹ * z = z
          simp
        mul_smul := fun g h z => by
          show ((g.2.2.2 * h.2.2.2 : ℂˣ) : ℂ)⁻¹ * z = (g.2.2.2 : ℂ)⁻¹ * ((h.2.2.2 : ℂ)⁻¹ * z)
          simp [mul_comm, mul_left_comm] }
    ring := Algebra.adjoin ℂ {fun z : ℂ => z}
    variety := isCoordinateRing_line
    regular_inv := fun _ _ => Algebra.mem_top
    regular_smul := fun a ha => ?_ }, Equiv.refl ℂ, fun _ _ => rfl,
    Algebra.subset_adjoin (Set.mem_singleton _)⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := hx
    exact Subalgebra.mul_mem _
      (fst_mem_prodRing (a := fun h : EquivGroup Unit 0 0 => (h.2.2.2 : ℂ)⁻¹)
        (Algebra.subset_adjoin (Or.inr (by simp))))
      (snd_mem_prodRing (b := fun z : ℂ => z) (Algebra.subset_adjoin (Set.mem_singleton _)))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The two factors of `T_sc` act on the line through their algebraic characters and no others: the
action through a character of `ℂˣ × ℂˣ` is regular exactly if the character is `λ^a μ^b`. -/
theorem scaling_line_exists_iff (χ : ℂˣ × ℂˣ →* ℂˣ) :
    (∃ S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0,
      ∃ e : S.Point ≃ ℂ, (∀ (h : EquivGroup Unit 0 0) z, e (h • z) = (χ h.2.2 : ℂ) * e z) ∧
        (fun z => e z) ∈ S.ring) ↔
      ∃ a b : ℤ, ∀ c, χ c = c.1 ^ a * c.2 ^ b := by
  let R := equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0
  let mono (p : ℤ × ℤ) : ℂˣ × ℂˣ →* ℂ := (Units.coeHom ℂ).comp
    ((zpowGroupHom p.1).comp (MonoidHom.fst ℂˣ ℂˣ) * (zpowGroupHom p.2).comp (MonoidHom.snd ℂˣ ℂˣ))
  have hmono (p c) : mono p c = (c.1 : ℂ) ^ p.1 * (c.2 : ℂ) ^ p.2 := by simp [mono]
  constructor
  · rintro ⟨S, e, he, hS⟩
    have hχ : (fun h : EquivGroup Unit 0 0 => (χ h.2.2 : ℂ)) ∈ R := by
      have := regularMaps_complex.1 (linearMap_comp_mem_regularMaps
        (LinearMap.proj (e.symm 1)) (curry_mem_regularMaps (S.regular_smul _ hS)))
      simpa [he] using this
    have hadj : ∀ f ∈ R, (fun c => f ((), 1, c)) ∈
        Algebra.adjoin ℂ (Set.range fun p => (mono p : ℂˣ × ℂˣ → ℂ)) := by
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ((⟨a, -, rfl⟩ | ⟨⟨k, _⟩, rfl⟩) | ⟨⟨k, _⟩, rfl⟩) | hx
        · exact Subalgebra.algebraMap_mem _ (a ())
        · exact k.elim0
        · exact k.elim0
        · refine Algebra.subset_adjoin ?_
          rcases hx with rfl | rfl | rfl | rfl
          exacts [⟨(1, 0), funext fun c => by simp [hmono]⟩,
            ⟨(-1, 0), funext fun c => by simp [hmono]⟩,
            ⟨(0, 1), funext fun c => by simp [hmono]⟩, ⟨(0, -1), funext fun c => by simp [hmono]⟩]
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    have hspan := hadj _ hχ
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hspan
    have hcl : (Submonoid.closure (Set.range fun p => (mono p : ℂˣ × ℂˣ → ℂ)) : Set _) ⊆
        (fun f : ℂˣ × ℂˣ →* ℂ => (f : ℂˣ × ℂˣ → ℂ)) '' Set.range mono := by
      intro f hf
      induction hf using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨p, rfl⟩ := hx
        exact ⟨_, ⟨p, rfl⟩, rfl⟩
      | one => exact ⟨_, ⟨0, rfl⟩, funext fun c => by simp [hmono]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hx
        obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hy
        refine ⟨_, ⟨p + q, rfl⟩, funext fun c => ?_⟩
        simp only [hmono, Pi.mul_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ c.1.ne_zero,
          zpow_add₀ c.2.ne_zero]
        ring
    by_contra hno
    refine (linearIndependent_monoidHom (ℂˣ × ℂˣ) ℂ).notMem_span_image (s := Set.range mono)
      (x := (Units.coeHom ℂ).comp χ) ?_ (Submodule.span_mono hcl hspan)
    rintro ⟨p, hp⟩
    exact hno ⟨p.1, p.2, fun c => Units.ext (by simpa [hmono] using (DFunLike.congr_fun hp c).symm)⟩
  · rintro ⟨a, b, hab⟩
    have hz {u v : EquivGroup Unit 0 0 → ℂ} (hu : u ∈ R) (hv : v ∈ R) (huv : v = u⁻¹) (k : ℤ) :
        (fun h => u h ^ k) ∈ R := by
      subst huv
      obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
      · exact (funext fun h => by simp : (fun h => u h ^ (m : ℤ)) = u ^ m) ▸
          Subalgebra.pow_mem _ hu m
      · exact (funext fun h => by simp : (fun h => u h ^ (-(m : ℤ))) = u⁻¹ ^ m) ▸
          Subalgebra.pow_mem _ hv m
    have hχ : (fun h : EquivGroup Unit 0 0 => (χ h.2.2 : ℂ)) ∈ R :=
      (funext fun h => by simp [hab] : (fun h : EquivGroup Unit 0 0 => (χ h.2.2 : ℂ)) =
        (fun h => (h.2.2.1 : ℂ) ^ a) * fun h => (h.2.2.2 : ℂ) ^ b) ▸ Subalgebra.mul_mem _
          (hz (v := fun h => (h.2.2.1 : ℂ)⁻¹) (Algebra.subset_adjoin (Or.inr (by simp)))
            (Algebra.subset_adjoin (Or.inr (by simp))) rfl a)
          (hz (v := fun h => (h.2.2.2 : ℂ)⁻¹) (Algebra.subset_adjoin (Or.inr (by simp)))
            (Algebra.subset_adjoin (Or.inr (by simp))) rfl b)
    refine ⟨{
      Point := ℂ
      action :=
        { smul := fun h z => (χ h.2.2 : ℂ) * z
          one_smul := fun z => by
            show (χ 1 : ℂ) * z = z
            simp
          mul_smul := fun g h z => by
            show (χ (g.2.2 * h.2.2) : ℂ) * z = (χ g.2.2 : ℂ) * ((χ h.2.2 : ℂ) * z)
            simp [mul_assoc] }
      ring := Algebra.adjoin ℂ {fun z : ℂ => z}
      variety := isCoordinateRing_line
      regular_inv := fun _ _ => Algebra.mem_top
      regular_smul := fun a ha => ?_ }, Equiv.refl ℂ, fun _ _ => rfl,
      Algebra.subset_adjoin (Set.mem_singleton _)⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := hx
      exact Subalgebra.mul_mem _ (fst_mem_prodRing hχ)
        (snd_mem_prodRing (b := fun z : ℂ => z) (Algebra.subset_adjoin (Set.mem_singleton _)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The functions on `B^ℓ`: the polynomials in the entries and in the inverse diagonal entries. -/
def borelFunctions (n ℓ : ℕ) : Subalgebra ℂ ((Fin ℓ → borelSubgroup n) → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun (p : Fin ℓ × Fin n × Fin n) b =>
      ((b p.1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2) ∪
    Set.range fun (p : Fin ℓ × Fin n) b =>
      (((b p.1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹)

/-- The affine varieties with a regular action of `B^ℓ` alone are the spaces for trivial `G` on which
`T_sc` acts trivially. -/
theorem borel_action_iff {P : Type} [MulAction (Fin ℓ → borelSubgroup n) P]
    (R : Subalgebra ℂ (P → ℂ)) :
    (IsCoordinateRing R ∧ ∀ a ∈ R, (fun p : (Fin ℓ → borelSubgroup n) × P => a (p.1 • p.2)) ∈
        prodRing (borelFunctions n ℓ) R) ↔
      ∃ (S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ) (e : S.Point ≃ P),
        (∀ (h : EquivGroup Unit n ℓ) z, e (h • z) = h.2.1 • e z) ∧
          ∀ a : P → ℂ, (fun z => a (e z)) ∈ S.ring ↔ a ∈ R := by
  constructor
  · rintro ⟨hR, hreg⟩
    have hB : ∀ a ∈ borelFunctions n ℓ, (fun h : EquivGroup Unit n ℓ => a h.2.1) ∈
        equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    exact ⟨{ Point := P
             action := MulAction.compHom P ((MonoidHom.fst _ _).comp (MonoidHom.snd Unit _))
             ring := R
             variety := hR
             regular_inv := fun _ _ => Algebra.mem_top
             regular_smul := fun a ha => comp_mem_of_mem_prodRing
               (φ := fun p : EquivGroup Unit n ℓ × P => p.1.2.1) (ψ := Prod.snd)
               (fun b hb => fst_mem_prodRing (hB b hb)) (fun b hb => snd_mem_prodRing hb)
               (hreg a ha) }, Equiv.refl P, fun _ _ => rfl, fun _ => Iff.rfl⟩
  · rintro ⟨S, e, he, hring⟩
    refine ⟨isCoordinateRing_of_equiv S e hring, fun a ha => ?_⟩
    have hG : ∀ b ∈ equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ,
        (fun h => b ((), h, 1)) ∈ borelFunctions n ℓ := fun b hb => by
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ((⟨a, _, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
        · exact Subalgebra.algebraMap_mem _ (a ())
        · exact Algebra.subset_adjoin (Or.inl ⟨p, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)
        · rcases hx with rfl | rfl | rfl | rfl <;> simp <;> exact (borelFunctions n ℓ).one_mem
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    have h := comp_mem_of_mem_prodRing (T := prodRing (borelFunctions n ℓ) R)
      (φ := fun p : (Fin ℓ → borelSubgroup n) × P => ((), p.1, 1)) (ψ := fun p => e.symm p.2)
      (fun b hb => fst_mem_prodRing (hG b hb))
      (fun b hb => snd_mem_prodRing ((hring fun z => b (e.symm z)).1 (by simpa using hb)))
      (S.regular_smul _ ((hring a).2 ha))
    simpa [he] using h

/-- On `𝔤 × (G × 𝔫)^ℓ`, `ℓ > 0`, the group `G` acts freely. -/
theorem configuration_space_free (k : Fin ℓ) {h : GL (Fin n) ℂ}
    {z : (OblomkovRozansky.configurationSpace n ℓ).Point}
    (hz : ((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n ℓ) • z = z) : h = 1 := by
  have e : h * z.g k * 1⁻¹ = z.g k := congrFun (congrArg OblomkovRozansky.ConfigPoint.g hz) k
  simpa using e

end MatrixFactorization.SettingSanity

end
