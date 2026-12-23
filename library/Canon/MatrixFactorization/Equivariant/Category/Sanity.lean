import Canon.Lemmas.FurtherTheory.EquivariantResolution.Comparison
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.TorusForm
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.Lemmas.OblomkovRozansky.GeneratorEquations
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.GeneratorUniqueness
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.FurtherNotions.ChevalleyEilenberg
import Canon.Lemmas.FurtherNotions.EquivariantSplit
import Canon.Lemmas.FurtherNotions.MixedCorrections.Presentation
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.ConvolutionRank
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ClassesDistinct
import Canon.MatrixFactorization.Equivariant.Category
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.MatrixFactorization.Equivariant.Tensor
import Canon.OblomkovRozansky.KoszulMatrices
import Mathlib.Analysis.Complex.Cardinality

/-!
# Examples of equivariant matrix factorizations

The space is `ℂ × ℂ × ℂ²` with `n = 2` and one copy of the Borel subgroup: the torus `T_sc` scales
the first two coordinates with the degrees of `X` and `Y`, and the Borel subgroup moves the last.

The homotopy category is tested on these objects, on the Koszul factorization `x · y` and its tensor
square and, for two copies of the Borel subgroup, on the factorizations of the unit and of a
crossing.  There are also a line with no copy, a point with two copies, and a point with the
standard representation of the Borel subgroup of `GL 3`, where the bracket of two roots is not zero.

Plain factorizations are compared with the data `(M, D, ∂_1, …, ∂_ℓ)` without a grading and with the
graded ones.  The split factorizations, whose corrections are a sum of one for each copy, form an
equivalent category if the representations may have any dimension.  Every total differential on a
free resolution comes from exactly one factorization, and the morphisms are the homotopy classes of
the maps of free resolutions; the maps themselves are those that are given on `Λ 𝔫^ℓ ⊗ M`.  The
factorizations with finite-dimensional representations are fewer than all, also up to isomorphism.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization.CategorySanity

/-- A submodule through which all corrections factor and which they kill gives a filtration. -/
theorem exists_filtration {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} {d : S.Field W W}
    (K : Submodule ℂ W) (hρ : ∀ h, ∀ w ∈ K, ρ h w ∈ K) (hσ : ∀ w ∈ K, σ w ∈ K)
    (hd : ∀ T, T ≠ ∅ → ∀ z w, d T z w ∈ K) (hK : ∀ T, T ≠ ∅ → ∀ z, ∀ w ∈ K, d T z w = 0) :
    ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ W), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k h, ∀ w ∈ Φ k, ρ h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, σ w ∈ Φ k) ∧
        ∀ T, T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, d T z w ∈ Φ (k + 1) :=
  ⟨2, fun k => if k = 0 then ⊤ else if k = 1 then K else ⊥, rfl, rfl,
    fun i j hij => by rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all,
    fun k h w hw => by rcases k with _ | _ | k <;> simp_all,
    fun k w hw => by rcases k with _ | _ | k <;> simp_all,
    fun T hT z k w hw => by rcases k with _ | _ | k <;> simp_all⟩

/-- With one copy of the Borel subgroup no form involves several copies. -/
theorem not_exists_copy_ne {n : ℕ} {T : Finset (Root n 1)} :
    ¬∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy :=
  fun ⟨_, _, _, _, h⟩ => h (Subsingleton.elim _ _)

/-- The group of the examples. -/
abbrev H : Type := EquivGroup Unit 2 1

/-- All functions on the trivial group. -/
abbrev R : Subalgebra ℂ (Unit → ℂ) := ⊤

/-- The action on the space of the examples. -/
abbrev pointAction : MulAction H (ℂ × ℂ × (Fin 2 → ℂ)) where
  smul h z := (((h.2.2.1 : ℂ) ^ 2)⁻¹ * z.1, (h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) ^ 2 * z.2.1,
    Matrix.mulVec ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) z.2.2)
  one_smul z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (((1 : ℂˣ) : ℂ) ^ 2)⁻¹ * z.1 = z.1
      simp
    · show ((1 : ℂˣ) : ℂ) ^ 2 * ((1 : ℂˣ) : ℂ) ^ 2 * z.2.1 = z.2.1
      simp
    · show Matrix.mulVec (((1 : borelSubgroup 2) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        z.2.2 = z.2.2
      simp
  mul_smul g h z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (((g.2.2.1 * h.2.2.1 : ℂˣ) : ℂ) ^ 2)⁻¹ * z.1 = _ * (_ * z.1)
      simp [mul_pow]
      ring
    · show ((g.2.2.1 * h.2.2.1 : ℂˣ) : ℂ) ^ 2 * ((g.2.2.2 * h.2.2.2 : ℂˣ) : ℂ) ^ 2 * z.2.1 =
        _ * _ * (_ * _ * z.2.1)
      simp [mul_pow]
      ring
    · show Matrix.mulVec
          (((g.2.1 0 * h.2.1 0 : borelSubgroup 2) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
          z.2.2 = Matrix.mulVec ((g.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
            (Matrix.mulVec ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) z.2.2)
      simp [Matrix.mulVec_mulVec]

/-- The coordinates of the space of the examples. -/
def coordRing : Subalgebra ℂ (ℂ × ℂ × (Fin 2 → ℂ) → ℂ) :=
  Algebra.adjoin ℂ ({fun z => z.1, fun z => z.2.1} ∪ Set.range fun i z => z.2.2 i)

theorem mem_groupRing_lam :
    (fun h : H => (h.2.2.1 : ℂ)) ∈ equivGroupRing R 2 1 :=
  Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))

theorem mem_groupRing_lam_inv :
    (fun h : H => (h.2.2.1 : ℂ)⁻¹) ∈ equivGroupRing R 2 1 :=
  Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

theorem mem_groupRing_mu :
    (fun h : H => (h.2.2.2 : ℂ)) ∈ equivGroupRing R 2 1 :=
  Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert _ _))))

theorem mem_groupRing_mu_inv :
    (fun h : H => (h.2.2.2 : ℂ)⁻¹) ∈ equivGroupRing R 2 1 :=
  Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ rfl))))

theorem mem_groupRing_entry (i j : Fin 2) :
    (fun h : H => ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j) ∈
      equivGroupRing R 2 1 :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))

theorem mem_groupRing_entry_inv (i : Fin 2) :
    (fun h : H => (((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i)⁻¹) ∈
      equivGroupRing R 2 1 :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, i), rfl⟩))

theorem coord_fst : (fun z : ℂ × ℂ × (Fin 2 → ℂ) => z.1) ∈ coordRing :=
  Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))

theorem coord_snd : (fun z : ℂ × ℂ × (Fin 2 → ℂ) => z.2.1) ∈ coordRing :=
  Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ rfl))

theorem coord_vec (i : Fin 2) : (fun z : ℂ × ℂ × (Fin 2 → ℂ) => z.2.2 i) ∈ coordRing :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- The space of the examples. -/
def space : BorelSpace Unit R 2 1 where
  Point := ℂ × ℂ × (Fin 2 → ℂ)
  action := pointAction
  ring := coordRing
  variety := isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩)
    (fun _ _ h => Prod.ext (h _ (Or.inl (Or.inl rfl))) (Prod.ext (h _ (Or.inl (Or.inr rfl)))
      (funext fun i => h _ (Or.inr ⟨i, rfl⟩)))) fun χ =>
      ⟨(χ ⟨_, coord_fst⟩, χ ⟨_, coord_snd⟩, fun i => χ ⟨_, coord_vec i⟩),
        by rintro _ ((rfl | rfl) | ⟨i, rfl⟩) <;> rfl⟩
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (rfl | rfl) | ⟨i, rfl⟩
      · have h := Subalgebra.mul_mem _
          (fst_mem_prodRing (R' := coordRing) (pow_mem mem_groupRing_lam_inv 2))
          (snd_mem_prodRing (R := equivGroupRing R 2 1) (R' := coordRing) coord_fst)
        convert h using 1
        funext p
        exact congrArg (· * p.2.1) (inv_pow _ 2).symm
      · exact Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ (fst_mem_prodRing (pow_mem mem_groupRing_lam 2))
            (fst_mem_prodRing (pow_mem mem_groupRing_mu 2)))
          (snd_mem_prodRing coord_snd)
      · show (fun p : H × (ℂ × ℂ × (Fin 2 → ℂ)) => Matrix.mulVec
          ((p.1.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) p.2.2.2 i) ∈ _
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact Subalgebra.add_mem _
          (Subalgebra.mul_mem _ (fst_mem_prodRing (mem_groupRing_entry i 0))
            (snd_mem_prodRing (coord_vec 0)))
          (Subalgebra.mul_mem _ (fst_mem_prodRing (mem_groupRing_entry i 1))
            (snd_mem_prodRing (coord_vec 1)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- A character of the group is a regular function. -/
def IsRegularChar {n ℓ : ℕ} (χ : EquivGroup Unit n ℓ →* ℂˣ) : Prop :=
  (fun h => (χ h : ℂ)) ∈ equivGroupRing R n ℓ

/-- The character `λ`. -/
def lamChar : H →* ℂˣ where
  toFun h := h.2.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The character `μ`. -/
def muChar : H →* ℂˣ where
  toFun h := h.2.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem borel_entry_zero (b : borelSubgroup 2) :
    ((b : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
  b.2 (show (0 : Fin 2) < 1 by decide)

theorem borel_entry_mul (b c : borelSubgroup 2) (i : Fin 2) :
    (((b * c : borelSubgroup 2) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i =
      ((b : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i *
        ((c : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i := by
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, borel_entry_zero]

/-- The character given by a diagonal entry. -/
def entryChar (i : Fin 2) : H →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun h => ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i
      map_one' := by simp
      map_mul' := fun g h => borel_entry_mul (g.2.1 0) (h.2.1 0) i }

theorem entryChar_apply (i : Fin 2) (h : H) :
    (entryChar i h : ℂ) = ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i :=
  rfl

/-- The only root. -/
def root : Root 2 1 := ⟨0, 0, 1, by decide⟩

theorem root_eq (a : Root 2 1) : a = root := by
  have hr : a.row = 0 ∧ a.col = 1 := by
    have := a.row_lt_col
    revert this
    generalize a.row = i
    generalize a.col = j
    fin_cases i <;> fin_cases j <;> simp
  exact Root.ext (Subsingleton.elim _ _) hr.1 hr.2

theorem entryChar_root (i : Fin 2) (t : ℂ) : entryChar i (rootSubgroup (G := Unit) root t) = 1 := by
  refine Units.ext ?_
  rw [entryChar_apply]
  fin_cases i <;> simp [rootSubgroup, root, Matrix.transvection]

/-- The representation on `ℂ × ℂ` by two characters. -/
def charRep {n ℓ : ℕ} (χ χ' : EquivGroup Unit n ℓ →* ℂˣ) :
    Representation ℂ (EquivGroup Unit n ℓ) (ℂ × ℂ) where
  toFun h := LinearMap.prodMap ((χ h : ℂ) • LinearMap.id) ((χ' h : ℂ) • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

@[local simp] theorem charRep_apply {n ℓ : ℕ} (χ χ' : EquivGroup Unit n ℓ →* ℂˣ)
    (h : EquivGroup Unit n ℓ) (v : ℂ × ℂ) :
    charRep χ χ' h v = ((χ h : ℂ) * v.1, (χ' h : ℂ) * v.2) :=
  rfl

theorem isRationalRep_charRep {n ℓ : ℕ} {χ χ' : EquivGroup Unit n ℓ →* ℂˣ} (hχ : IsRegularChar χ)
    (hχ' : IsRegularChar χ') : IsRationalRep R (charRep χ χ') := fun v => by
  have := add_mem (smul_vec_mem_regularMaps hχ ((v.1, 0) : ℂ × ℂ))
    (smul_vec_mem_regularMaps hχ' ((0, v.2) : ℂ × ℂ))
  convert this using 1
  funext h
  ext <;> simp

/-- The parity for which the first summand is even and the second odd. -/
def evenOdd : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- A factorization is isomorphic to the given representation, parity and field. -/
def IsModel {F : space.Point → ℂ} (X : EquivariantFactorization space F) {W : Type}
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ H W) (σ : W →ₗ[ℂ] W)
    (d : space.Field W W) : Prop :=
  ∃ e : X.carrier ≃ₗ[ℂ] W, (∀ h w, e (X.rep h w) = ρ h (e w)) ∧
    (∀ w, e (X.sign w) = σ (e w)) ∧ ∀ T z w, e (X.diff T z w) = d T z (e w)

/-- The differential that exchanges the two summands by the functions `f` and `g`. -/
def swapField (f g : space.Point → ℂ) : space.Point → (ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) := fun z =>
  LinearMap.prod (g z • LinearMap.snd ℂ ℂ ℂ) (f z • LinearMap.fst ℂ ℂ ℂ)

@[local simp] theorem swapField_apply (f g : space.Point → ℂ) (z : space.Point) (v : ℂ × ℂ) :
    swapField f g z v = (g z * v.2, f z * v.1) :=
  rfl

/-- The rank two factorization of `F = f * g`, for invariant functions of the weights of the two
characters. -/
def swapObject {χ χ' : H →* ℂˣ} (hχ : IsRegularChar χ) (hχ' : IsRegularChar χ')
    {F : space.Point → ℂ} (f g : space.Point → ℂ) (hF : ∀ z, f z * g z = F z)
    (hf : f ∈ space.ring) (hg : g ∈ space.ring)
    (hs : ∀ (s : StrongGroup Unit 2 1) z,
      f (strongIncl Unit 2 1 s • z) * (χ (strongIncl Unit 2 1 s) : ℂ) =
        (s.2.2.2 : ℂ) * (χ' (strongIncl Unit 2 1 s) : ℂ) * f z ∧
      g (strongIncl Unit 2 1 s • z) * (χ' (strongIncl Unit 2 1 s) : ℂ) =
        (s.2.2.2 : ℂ) * (χ (strongIncl Unit 2 1 s) : ℂ) * g z)
    (hu : ∀ t z, f (rootSubgroup (G := Unit) root t • z) = f z ∧
      g (rootSubgroup (G := Unit) root t • z) = g z)
    (hc : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1 ∧ χ' (rootSubgroup (G := Unit) root t) = 1) :
    EquivariantFactorization space F :=
  EquivariantFactorization.ofStrict space _ (charRep χ χ') (isRationalRep_charRep hχ hχ') evenOdd
    (fun v => by simp [evenOdd])
    (fun h v => by simp [evenOdd])
    (swapField f g)
    (fun v => by
      have := add_mem (smul_vec_mem_regularMaps hg ((v.2, 0) : ℂ × ℂ))
        (smul_vec_mem_regularMaps hf ((0, v.1) : ℂ × ℂ))
      convert this using 1
      funext z
      ext <;> simp)
    (fun z v => by simp [evenOdd])
    (fun s z v => by
      ext
      · simp only [swapField_apply, charRep_apply, Prod.smul_mk, smul_eq_mul]
        linear_combination v.2 * (hs s z).2
      · simp only [swapField_apply, charRep_apply, Prod.smul_mk, smul_eq_mul]
        linear_combination v.1 * (hs s z).1)
    (fun a t z v => by
      rw [root_eq a]
      simp [(hu t z).1, (hu t z).2, (hc t).1, (hc t).2])
    (fun z v => by ext <;> simp [← hF z] <;> ring)

theorem isRegularChar_one {n ℓ : ℕ} : IsRegularChar (1 : EquivGroup Unit n ℓ →* ℂˣ) :=
  (equivGroupRing R n ℓ).one_mem

theorem isRegularChar_mu : IsRegularChar muChar := mem_groupRing_mu

theorem isRegularChar_lam_mu : IsRegularChar (lamChar ^ 2 * muChar) :=
  Subalgebra.mul_mem _ (pow_mem mem_groupRing_lam 2) mem_groupRing_mu

theorem isRegularChar_entry_mu_inv (i : Fin 2) : IsRegularChar (entryChar i * muChar⁻¹) := by
  have := Subalgebra.mul_mem _ (mem_groupRing_entry i i) mem_groupRing_mu_inv
  show (fun h => ((entryChar i * muChar⁻¹) h : ℂ)) ∈ _
  convert this using 1
  funext h
  exact congrArg ((entryChar i h : ℂ) * ·) (Units.val_inv_eq_inv_val (muChar h))

theorem fst_mem : (fun z : space.Point => z.1) ∈ space.ring :=
  coord_fst

theorem snd_mem : (fun z : space.Point => z.2.1) ∈ space.ring :=
  coord_snd

theorem vec_mem (i : Fin 2) : (fun z : space.Point => z.2.2 i) ∈ space.ring :=
  coord_vec i

theorem smul_fst (h : H) (z : space.Point) :
    (h • z).1 = ((h.2.2.1 : ℂ) ^ 2)⁻¹ * z.1 :=
  rfl

theorem smul_snd (h : H) (z : space.Point) :
    (h • z).2.1 = (h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) ^ 2 * z.2.1 :=
  rfl

theorem smul_vec (h : H) (z : space.Point) :
    (h • z).2.2 = Matrix.mulVec ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) z.2.2 :=
  rfl

/-- The rank two factorization of `x y`, `x` and `y` of the degrees of `X` and `Y`, is an object. -/
theorem koszul_is_object :
    ∃ X : EquivariantFactorization space (fun z => z.1 * z.2.1),
      IsModel X (charRep (lamChar ^ 2 * muChar) 1) evenOdd
        (Forms.single ∅ (swapField (fun z => z.1) fun z => z.2.1)) := by
  refine ⟨swapObject isRegularChar_lam_mu isRegularChar_one (fun z => z.1) (fun z => z.2.1)
    (fun _ => rfl) fst_mem
    snd_mem (fun s z => ⟨?_, ?_⟩) (fun t z => ⟨?_, ?_⟩) (fun t => ⟨?_, rfl⟩),
    LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  · simp only [smul_fst, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.one_apply,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    have h := s.2.2.1.ne_zero
    simp [lamChar, muChar, strongIncl]
    field_simp
  · simp [smul_snd, lamChar, muChar, strongIncl, -mul_eq_mul_right_iff]
    ring
  · simp [smul_fst, rootSubgroup]
  · simp [smul_snd, rootSubgroup]
  · simp [lamChar, muChar, rootSubgroup]

/-- A coordinate that the unipotent radical fixes gives an object. -/
theorem invariant_is_object :
    ∃ X : EquivariantFactorization space (fun z => z.2.2 1 * 0),
      IsModel X (charRep 1 (entryChar 1 * muChar⁻¹)) evenOdd
        (Forms.single ∅ (swapField (fun z => z.2.2 1) 0)) := by
  refine ⟨swapObject isRegularChar_one (isRegularChar_entry_mu_inv 1) (fun z => z.2.2 1) 0
    (fun _ => rfl) (vec_mem 1) space.ring.zero_mem (fun s z => ⟨?_, by simp⟩) (fun t z => ⟨?_, rfl⟩)
    (fun t => ⟨rfl, ?_⟩), LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  · simp [smul_vec, entryChar_apply, muChar, strongIncl, Matrix.mulVec, dotProduct,
      -mul_eq_mul_right_iff]
    field_simp
  · simp [smul_vec, rootSubgroup, root, Matrix.mulVec, dotProduct, Matrix.transvection]
  · simp [entryChar_root]
    simp [muChar, rootSubgroup]

theorem forms_cases (T : Finset (Root 2 1)) : T = ∅ ∨ T = {root} := by
  rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  · refine Or.inr (Finset.eq_singleton_iff_unique_mem.2 ⟨root_eq a ▸ ha, fun b _ => root_eq b⟩)

theorem bracketForm_eq_zero {W : Type} [AddCommGroup W] [Module ℂ W] (a : Root 2 1)
    (m : Finset (Root 2 1) → space.Point → W) : space.bracketForm a m = 0 := by
  have : IsEmpty {j : Fin 2 // a.row < j ∧ j < a.col} := by
    rw [root_eq a]
    exact ⟨fun j => by
      have h₁ : (0 : ℕ) < (j.1 : ℕ) := j.2.1
      have h₂ : (j.1 : ℕ) < 1 := j.2.2
      omega⟩
  exact Finset.sum_eq_zero fun j _ => isEmptyElim j

theorem ce_apply {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ H W)
    (m : Finset (Root 2 1) → space.Point → W) (z : space.Point) :
    space.ce ρ m ∅ z = 0 ∧ space.ce ρ m {root} z = space.lie ρ root (m ∅) z := by
  have h : space.ce ρ m = Forms.ext root (space.lieForm ρ root m) := by
    have : Subsingleton (Root 2 1) := ⟨fun a b => (root_eq a).trans (root_eq b).symm⟩
    simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.mem_univ, Finset.filter_true]
    rw [Fintype.sum_subsingleton _ root, bracketForm_eq_zero, sub_zero]
  rw [h]
  simp [Forms.ext_apply, BorelSpace.lieForm]

theorem act_empty {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (d : space.Field W W')
    (m : Finset (Root 2 1) → space.Point → W) (z : space.Point) :
    space.act σ σ' d m ∅ z = d ∅ z (m ∅ z) := by
  simp [BorelSpace.act, Forms.mul]

theorem act_root {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (d : space.Field W W')
    (m : Finset (Root 2 1) → space.Point → W) (z : space.Point) :
    space.act σ σ' d m {root} z =
      σ' (d ∅ z (σ (m {root} z))) + d {root} z (m ∅ z) := by
  have hp : ({root} : Finset (Root 2 1)).powerset = {∅, {root}} := by
    ext T
    rcases forms_cases T with rfl | rfl <;> simp
  simp [BorelSpace.act, Forms.mul, hp]

/-- The representation with the weights of an extension by the unipotent radical. -/
abbrev extensionRep : Representation ℂ H (ℂ × ℂ) :=
  charRep (entryChar 0 * (entryChar 1)⁻¹) 1

/-- The map `(a, b) ↦ (b, 0)` as a correction of degree one. -/
def extensionField : space.Field (ℂ × ℂ) (ℂ × ℂ) :=
  Forms.single {root} fun _ => LinearMap.prod (LinearMap.snd ℂ ℂ ℂ) 0

/-- A correction form with no differential gives an object. -/
theorem correction_is_object :
    ∃ X : EquivariantFactorization space 0,
      IsModel X extensionRep LinearMap.id extensionField := by
  have hχ : IsRegularChar (entryChar 0 * (entryChar 1)⁻¹) := by
    have := Subalgebra.mul_mem _ (mem_groupRing_entry 0 0) (mem_groupRing_entry_inv 1)
    show (fun h => ((entryChar 0 * (entryChar 1)⁻¹) h : ℂ)) ∈ _
    convert this using 1
    funext h
    exact congrArg ((entryChar 0 h : ℂ) * ·) (Units.val_inv_eq_inv_val (entryChar 1 h))
  have h0 : extensionField ∅ = 0 := Forms.single_apply_ne (Finset.singleton_ne_empty _).symm _
  have h1 : extensionField {root} = fun _ => LinearMap.prod (LinearMap.snd ℂ ℂ ℂ) 0 :=
    Forms.single_apply_self _ _
  refine ⟨{
    carrier := ℂ × ℂ
    rep := extensionRep
    rational := isRationalRep_charRep hχ isRegularChar_one
    sign := LinearMap.id
    sign_sign := fun _ => rfl
    sign_rep := fun _ _ => rfl
    diff := extensionField
    homogeneous :=
      { regular := fun T v => by
          rcases forms_cases T with rfl | rfl
          · simp only [h0]
            exact Submodule.zero_mem _
          · simp only [h1]
            exact const_mem_regularMaps _
        parity := fun T z v => by
          rcases forms_cases T with rfl | rfl <;> simp [h0, h1]
        equivariant := fun s T z v => by
          rcases forms_cases T with rfl | rfl
          · ext <;> simp [h0]
          · have hw : monomialWeight Unit {root} s = rootWeight Unit root s := by
              simp [monomialWeight]
            simp only [h1, hw]
            ext
            · simp [rootWeight, root, strongIncl, entryChar_apply]
              field_simp
            · simp }
    filtered := exists_filtration (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ))
      (by simp +contextual) (by simp)
      (fun T hT => by rw [(forms_cases T).resolve_left hT, h1]; simp)
      fun T hT => by rw [(forms_cases T).resolve_left hT, h1]; simp +contextual
    total_total := fun m hm => by
      have e : ∀ x z, space.totalOp extensionRep LinearMap.id extensionField x ∅ z = 0 :=
        fun x z => by simp [BorelSpace.totalOp, (ce_apply _ x z).1, act_empty, h0]
      funext T z
      rcases forms_cases T with rfl | rfl
      · rw [e]
        simp [BorelSpace.potentialMul]
      · show space.ce extensionRep _ {root} z + space.act _ _ _ _ {root} z = _
        rw [(ce_apply _ _ z).2, act_root, h0,
          show space.totalOp extensionRep LinearMap.id extensionField m ∅ = 0 from funext (e m),
          BorelSpace.lie_zero]
        simp [BorelSpace.potentialMul]
    diff_of_copy_ne := fun _ _ h => absurd h not_exists_copy_ne },
    LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem curveDeriv_affine {V : Type} [AddCommGroup V] [Module ℂ V] (v w : V) :
    curveDeriv (fun t : ℂ => v + t • w) = w :=
  curveDeriv_eq fun φ => by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (φ w)).const_add (φ v)

/-- The derivative along the root moves the first coordinate of the vector by the second. -/
theorem lie_vec_zero {χ χ' : H →* ℂˣ}
    (h : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1 ∧ χ' (rootSubgroup (G := Unit) root t) = 1)
    (a b : ℂ) :
    space.lie (charRep χ χ') root (fun z => (a * z.2.2 0, b * z.2.2 0)) =
      fun z => (-(a * z.2.2 1), -(b * z.2.2 1)) := by
  have e : (fun t => space.mapRep (charRep χ χ') (rootSubgroup root t)
      fun z => ((a * z.2.2 0, b * z.2.2 0) : ℂ × ℂ)) =
      fun t => (fun z : space.Point => ((a * z.2.2 0, b * z.2.2 0) : ℂ × ℂ)) +
        t • fun z => (-(a * z.2.2 1), -(b * z.2.2 1)) := by
    funext t z
    have hv : ((rootSubgroup (G := Unit) root t)⁻¹ • z).2.2 0 = z.2.2 0 + -t * z.2.2 1 := by
      rw [rootSubgroup_inv, smul_vec]
      simp [rootSubgroup, root, Matrix.mulVec, dotProduct, Matrix.transvection]
    ext <;> simp [(h t).1, (h t).2, hv] <;> ring
  rw [BorelSpace.lie, e, curveDeriv_affine]

theorem lie_const {χ χ' : H →* ℂˣ}
    (h : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1 ∧ χ' (rootSubgroup (G := Unit) root t) = 1)
    (v : ℂ × ℂ) : space.lie (charRep χ χ') root (fun _ => v) = 0 := by
  rw [BorelSpace.lie, show (fun t => space.mapRep (charRep χ χ') (rootSubgroup root t) fun _ => v) =
    fun _ => fun _ => v from funext fun t => funext fun z => by simp [(h t).1, (h t).2]]
  exact curveDeriv_const _

/-- A coordinate that the unipotent radical moves gives no object: `ce` and `D` do not commute. -/
theorem moving_is_not_object :
    ¬∃ X : EquivariantFactorization space 0,
      IsModel X (charRep 1 (entryChar 0 * muChar⁻¹)) evenOdd
        (Forms.single ∅ (swapField (fun z => z.2.2 0) 0)) := by
  rintro ⟨X, e, hρ, hσ, hd⟩
  let v := e.symm ((1 : ℂ), (0 : ℂ))
  have hm : Forms.single ∅ (fun _ => v) ∈ space.cochains X.carrier :=
    BorelSpace.single_mem_cochains _ (const_mem_regularMaps v)
  have hlie : ∀ f ∈ regularMaps space.ring X.carrier,
      (fun z => e (space.lie X.rep root f z)) =
        space.lie (charRep 1 (entryChar 0 * muChar⁻¹)) root (fun z => e (f z)) := fun f hf =>
    (BorelSpace.lie_linearMap X.rational e.toLinearMap hρ root hf).symm
  have htriv : ∀ t, (1 : H →* ℂˣ) (rootSubgroup root t) = 1 ∧
      (entryChar 0 * muChar⁻¹) (rootSubgroup (G := Unit) root t) = 1 := fun t =>
    ⟨rfl, by rw [MonoidHom.mul_apply, entryChar_root]; simp [muChar, rootSubgroup]⟩
  have h0 : ∀ z, e (X.total (Forms.single ∅ fun _ => v) ∅ z) = (0, z.2.2 0) := fun z => by
    simp [EquivariantFactorization.total, BorelSpace.totalOp, (ce_apply _ _ z).1, act_empty, hd,
      Forms.single_apply_self, v]
  have h1 : X.total (Forms.single ∅ fun _ => v) {root} = 0 := funext fun z => e.injective <| by
    have := congrFun (hlie _ (const_mem_regularMaps v)) z
    simp [EquivariantFactorization.total, BorelSpace.totalOp, (ce_apply _ _ z).2, act_root, hd,
      Forms.single_apply_self, Forms.single_apply_ne, this, v, lie_const htriv]
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (1 : ℂ))
  have h2 : X.total (X.total (Forms.single ∅ fun _ => v)) {root} p = 0 :=
    (congrFun (congrFun (X.total_total _ hm) {root}) p).trans (zero_smul ℂ _)
  have h3 := congrArg e h2
  rw [show X.total (X.total (Forms.single ∅ fun _ => v)) {root} p =
      space.ce X.rep (X.total (Forms.single ∅ fun _ => v)) {root} p +
        space.act X.sign X.sign X.diff (X.total (Forms.single ∅ fun _ => v)) {root} p from rfl,
    (ce_apply _ _ p).2, act_root, map_add,
    congrFun (hlie _ (X.total_mem_cochains hm ∅)) p, h1, funext h0, map_add, hd {root},
    Forms.single_apply_ne (Finset.singleton_ne_empty root), Pi.zero_apply] at h3
  have hl := lie_vec_zero htriv 0 1
  simp only [zero_mul, one_mul, neg_zero] at hl
  simp [hl, p] at h3

/-- The representation by the characters of two even vectors and of an odd one. -/
def weakRep : Representation ℂ H ((ℂ × ℂ) × ℂ) where
  toFun h := LinearMap.prodMap (charRep (entryChar 0) 1 h)
    (((entryChar 0 * muChar⁻¹) h : ℂ) • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by
    refine LinearMap.ext fun v => Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [mul_assoc]
    · simp
    · simp only [map_mul, Units.val_mul, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Module.End.mul_apply, smul_eq_mul]
      ring

theorem weakRep_apply (h : H) (v : (ℂ × ℂ) × ℂ) : weakRep h v =
    (((entryChar 0 h : ℂ) * v.1.1, v.1.2), ((entryChar 0 * muChar⁻¹) h : ℂ) * v.2) := by
  ext <;> simp [weakRep]

theorem isRationalRep_weakRep : IsRationalRep R weakRep := fun v => by
  have := add_mem (add_mem
    (smul_vec_mem_regularMaps (mem_groupRing_entry 0 0) (((v.1.1, 0), 0) : (ℂ × ℂ) × ℂ))
    (smul_vec_mem_regularMaps (isRegularChar_entry_mu_inv 0) (((0, 0), v.2) : (ℂ × ℂ) × ℂ)))
    (const_mem_regularMaps (((0, v.1.2), 0) : (ℂ × ℂ) × ℂ))
  convert this using 1
  funext h
  simp [weakRep_apply, entryChar_apply]

theorem weakRep_root (t : ℂ) : weakRep (rootSubgroup root t) = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [weakRep_apply, MonoidHom.mul_apply, entryChar_root]
  simp [muChar, rootSubgroup]

/-- The parity for which the two vectors are even and the third is odd. -/
def weakSign : (ℂ × ℂ) × ℂ →ₗ[ℂ] (ℂ × ℂ) × ℂ :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

@[local simp] theorem weakSign_apply (v : (ℂ × ℂ) × ℂ) : weakSign v = (v.1, -v.2) :=
  rfl

/-- The differential `((a, b), c) ↦ (0, a - v₀ b)`; the root moves the coordinate `v₀`. -/
def weakOperator (z : space.Point) : (ℂ × ℂ) × ℂ →ₗ[ℂ] (ℂ × ℂ) × ℂ :=
  LinearMap.prod 0 (LinearMap.fst ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ (ℂ × ℂ) ℂ -
    z.2.2 0 • LinearMap.snd ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ (ℂ × ℂ) ℂ)

@[local simp] theorem weakOperator_apply (z : space.Point) (v : (ℂ × ℂ) × ℂ) :
    weakOperator z v = (0, v.1.1 - z.2.2 0 * v.1.2) :=
  rfl

/-- The correction `((a, b), c) ↦ ((v₁ b, 0), 0)`. -/
def weakCorrection (z : space.Point) : (ℂ × ℂ) × ℂ →ₗ[ℂ] (ℂ × ℂ) × ℂ :=
  (z.2.2 1 • (LinearMap.snd ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ (ℂ × ℂ) ℂ)).smulRight ((1, 0), 0)

@[local simp] theorem weakCorrection_apply (z : space.Point) (v : (ℂ × ℂ) × ℂ) :
    weakCorrection z v = ((z.2.2 1 * v.1.2, 0), 0) := by
  simp [weakCorrection]

/-- The correction is the failure of the differential to commute with the root. -/
theorem lie_weakOperator {f : space.Point → (ℂ × ℂ) × ℂ}
    (hf : f ∈ regularMaps space.ring ((ℂ × ℂ) × ℂ)) :
    space.lie weakRep root (fun z => weakOperator z (f z)) =
      fun z => weakOperator z (space.lie weakRep root f z + weakCorrection z (f z)) := by
  let P : (ℂ × ℂ) × ℂ →ₗ[ℂ] (ℂ × ℂ) × ℂ :=
    LinearMap.prod 0 (LinearMap.fst ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ (ℂ × ℂ) ℂ)
  let Q : (ℂ × ℂ) × ℂ →ₗ[ℂ] (ℂ × ℂ) × ℂ :=
    LinearMap.prod 0 (LinearMap.snd ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ (ℂ × ℂ) ℂ)
  have hL (L : (ℂ × ℂ) × ℂ →ₗ[ℂ] (ℂ × ℂ) × ℂ) : space.lie weakRep root (fun z => L (f z)) =
      fun z => L (space.lie weakRep root f z) :=
    BorelSpace.lie_pointwise isRationalRep_weakRep (L := fun _ => L) root
      (fun t z w => by simp only [weakRep_root, Module.End.one_apply]) hf
  have hv : space.lie (1 : Representation ℂ H ℂ) root (fun z => z.2.2 0) = fun z => -z.2.2 1 := by
    rw [BorelSpace.lie, ← curveDeriv_affine (fun z : space.Point => z.2.2 0) fun z => -z.2.2 1]
    congr 1
    funext t z
    rw [BorelSpace.mapRep_apply, rootSubgroup_inv, smul_vec]
    simp [rootSubgroup, root, Matrix.mulVec, dotProduct, Matrix.transvection]
  have hQ := BorelSpace.lie_bilinear (S := space) (ρ := (1 : Representation ℂ H ℂ))
    (ρ'' := weakRep) (fun w => const_mem_regularMaps w) isRationalRep_weakRep (LinearMap.lsmul ℂ _)
    (fun h c w => map_smul (weakRep h) c w) root (regularMaps_complex.2 (vec_mem 0))
    (linearMap_comp_mem_regularMaps Q hf)
  rw [hv, hL] at hQ
  have hm : (fun z => LinearMap.lsmul ℂ _ (z.2.2 0) (Q (f z))) ∈ regularMaps space.ring _ :=
    smul_mem_regularMaps (vec_mem 0) (linearMap_comp_mem_regularMaps Q hf)
  have e : (fun z => weakOperator z (f z)) =
      (fun z => P (f z)) + (-1 : ℂ) • fun z => LinearMap.lsmul ℂ _ (z.2.2 0) (Q (f z)) := by
    funext z
    simp [P, Q, sub_eq_add_neg]
  rw [e, BorelSpace.lie_add isRationalRep_weakRep root (linearMap_comp_mem_regularMaps P hf)
    (Submodule.smul_mem _ _ hm), BorelSpace.lie_smul isRationalRep_weakRep root _ hm, hL, hQ]
  funext z
  simp [P, Q]
  ring

/-- The differential with its correction. -/
def weakField : space.Field ((ℂ × ℂ) × ℂ) ((ℂ × ℂ) × ℂ) := fun T =>
  if T = ∅ then weakOperator else weakCorrection

theorem weakField_empty : weakField ∅ = weakOperator :=
  if_pos rfl

theorem weakField_root : weakField {root} = weakCorrection :=
  if_neg (Finset.singleton_ne_empty root)

theorem isHomogeneous_weakField :
    space.IsHomogeneous weakRep weakSign weakRep weakSign 1 weakField where
  regular T v := by
    rcases forms_cases T with rfl | rfl
    · have := add_mem (const_mem_regularMaps (R := space.ring) ((0, v.1.1) : (ℂ × ℂ) × ℂ))
        (smul_vec_mem_regularMaps (vec_mem 0) ((0, -v.1.2) : (ℂ × ℂ) × ℂ))
      convert this using 1
      funext z
      simp [weakField_empty, sub_eq_add_neg]
    · have := smul_vec_mem_regularMaps (vec_mem 1) (((v.1.2, 0), 0) : (ℂ × ℂ) × ℂ)
      convert this using 1
      funext z
      simp [weakField_root]
  parity T z v := by
    rcases forms_cases T with rfl | rfl <;> simp [weakField_empty, weakField_root]
  equivariant s T z v := by
    rcases forms_cases T with rfl | rfl
    · rw [weakField_empty, weakRep_apply, weakOperator_apply, weakOperator_apply, weakRep_apply]
      simp [smul_vec, entryChar_apply, muChar, strongIncl, Matrix.mulVec, dotProduct]
      exact ⟨rfl, by field_simp⟩
    · rw [weakField_root, show monomialWeight Unit {root} s = rootWeight Unit root s by
        simp [monomialWeight], weakRep_apply, weakCorrection_apply, weakCorrection_apply,
        weakRep_apply]
      simp [smul_vec, entryChar_apply, strongIncl, rootWeight, root, Matrix.mulVec, dotProduct]
      field_simp

theorem totalOp_weakField {m : Finset (Root 2 1) → space.Point → (ℂ × ℂ) × ℂ}
    (hm : m ∈ space.cochains ((ℂ × ℂ) × ℂ)) :
    space.totalOp weakRep weakSign weakField (space.totalOp weakRep weakSign weakField m) = 0 := by
  have e0 (x : Finset (Root 2 1) → space.Point → (ℂ × ℂ) × ℂ) (z) :
      space.totalOp weakRep weakSign weakField x ∅ z = weakOperator z (x ∅ z) := by
    rw [BorelSpace.totalOp, Pi.add_apply, Pi.add_apply, (ce_apply _ x z).1, act_empty,
      weakField_empty, zero_add]
  have e1 (x : Finset (Root 2 1) → space.Point → (ℂ × ℂ) × ℂ) (z) :
      space.totalOp weakRep weakSign weakField x {root} z = space.lie weakRep root (x ∅) z +
        (-weakOperator z (x {root} z) + weakCorrection z (x ∅ z)) := by
    rw [BorelSpace.totalOp, Pi.add_apply, Pi.add_apply, (ce_apply _ x z).2, act_root,
      weakField_empty, weakField_root]
    congr 2
    simp
  funext T z
  rcases forms_cases T with rfl | rfl
  · rw [e0, e0]
    simp
  · rw [e1, funext (e0 m), e1, lie_weakOperator (hm ∅)]
    simp

/-- The factorization with a differential that the root moves and the correction for it. -/
def weakObject : EquivariantFactorization space 0 where
  carrier := (ℂ × ℂ) × ℂ
  rep := weakRep
  rational := isRationalRep_weakRep
  sign := weakSign
  sign_sign v := by simp
  sign_rep h v := by simp [weakRep_apply]
  diff := weakField
  homogeneous := isHomogeneous_weakField
  filtered := exists_filtration
    (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ (ℂ × ℂ) ℂ))
    (by simp +contextual [weakRep_apply]) (by simp +contextual)
    (fun T hT => by rw [(forms_cases T).resolve_left hT, weakField_root]; simp)
    fun T hT => by rw [(forms_cases T).resolve_left hT, weakField_root]; simp +contextual
  total_total m hm := by
    rw [totalOp_weakField hm]
    funext T z
    simp [BorelSpace.potentialMul]
  diff_of_copy_ne _ _ h := absurd h not_exists_copy_ne

/-- The differential of a factorization need not commute with the unipotent radicals: a correction
may make up for it. -/
theorem exists_weaklyEquivariant :
    ∃ (S : BorelSpace Unit R 2 1) (X : EquivariantFactorization S 0) (a : Root 2 1) (t : ℂ)
      (z : S.Point) (w : X.carrier),
      X.diff ∅ (rootSubgroup (G := Unit) a t • z) (X.rep (rootSubgroup a t) w) ≠
        X.rep (rootSubgroup a t) (X.diff ∅ z w) := by
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (1 : ℂ))
  refine ⟨space, weakObject, root, 1, p, (((0 : ℂ), (1 : ℂ)), (0 : ℂ)), fun h => ?_⟩
  have h' : weakOperator (rootSubgroup (G := Unit) root 1 • p)
      (weakRep (rootSubgroup root 1) (((0 : ℂ), (1 : ℂ)), (0 : ℂ))) =
    weakRep (rootSubgroup root 1) (weakOperator p (((0 : ℂ), (1 : ℂ)), (0 : ℂ))) := h
  rw [weakRep_root] at h'
  simp [smul_vec, rootSubgroup, root, Matrix.mulVec, dotProduct, Matrix.transvection] at h'
  exact one_ne_zero (α := ℂ) h'

/-- The zero differential is no factorization of the potential `1`. -/
theorem one_is_not_object :
    ¬∃ X : EquivariantFactorization space 1, IsModel X (charRep 1 1) evenOdd 0 := by
  rintro ⟨X, e, -, -, hd⟩
  let v := e.symm ((1 : ℂ), (0 : ℂ))
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  have h := congrArg e (congrFun (congrFun (X.total_total _
    (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps v))) ∅) p)
  rw [show space.totalOp X.rep X.sign X.diff (X.total (Forms.single ∅ fun _ => v)) ∅ p =
      space.ce X.rep (X.total (Forms.single ∅ fun _ => v)) ∅ p +
        space.act X.sign X.sign X.diff (X.total (Forms.single ∅ fun _ => v)) ∅ p from rfl,
    (ce_apply _ _ p).1, act_empty, zero_add, hd ∅] at h
  simp [BorelSpace.potentialMul, Forms.single_apply_self, v] at h
  exact one_ne_zero (congrArg Prod.fst h.symm)

theorem entryChar_one_root (t : ℂ) :
    (1 : H →* ℂˣ) (rootSubgroup root t) = 1 ∧ (1 : H →* ℂˣ) (rootSubgroup root t) = 1 :=
  ⟨rfl, rfl⟩

/-- The rank two factorization with no differential, by two copies of a character. -/
def constantObject (χ : H →* ℂˣ) (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) : EquivariantFactorization space 0 :=
  swapObject hχ hχ 0 0 (fun _ => mul_zero _) space.ring.zero_mem space.ring.zero_mem
    (fun _ _ => ⟨by simp, by simp⟩) (fun _ _ => ⟨rfl, rfl⟩) fun t => ⟨hu t, hu t⟩

/-- The unit weights. -/
abbrev plainObject : EquivariantFactorization space 0 :=
  constantObject 1 isRegularChar_one fun _ => rfl

/-- The zero map. -/
def zeroHom {F : space.Point → ℂ} (X Y : EquivariantFactorization space F) : X ⟶ Y where
  field := 0
  homogeneous := BorelSpace.isHomogeneous_zero _
  comm m _ := by simp

theorem diff_constantObject (χ : H →* ℂˣ) (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) :
    (constantObject χ hχ hu).diff ∅ = fun _ => 0 := by
  show Forms.single (∅ : Finset (Root 2 1)) (swapField 0 0) ∅ = _
  rw [Forms.single_apply_self]
  funext z
  refine LinearMap.ext fun v => ?_
  exact Prod.ext (zero_mul _) (zero_mul _)

theorem diff_constantObject_root (χ : H →* ℂˣ) (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) :
    (constantObject χ hχ hu).diff {root} = 0 :=
  Forms.single_apply_ne (Finset.singleton_ne_empty root) (swapField 0 0)

/-- Without a differential, the identity is not homotopic to zero. -/
theorem id_not_homotopic_zero :
    ¬EquivariantFactorization.homotopic (𝟙 plainObject) (zeroHom plainObject plainObject) := by
  rintro ⟨h, -, e⟩
  let v : plainObject.carrier := ((1 : ℂ), (0 : ℂ))
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  have := congrFun (congrFun (e _ (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps v))) ∅) p
  have ht : ∀ m, plainObject.total m ∅ = 0 := fun m => funext fun z => by
    show space.ce plainObject.rep m ∅ z + space.act _ _ plainObject.diff m ∅ z = 0
    rw [(ce_apply _ m z).1, act_empty, diff_constantObject]
    simp
  rw [EquivariantFactorization.id_field, show (zeroHom plainObject plainObject).field = 0 from rfl,
    sub_zero, BorelSpace.act_idField plainObject.sign_sign, Pi.add_apply, Pi.add_apply, ht,
    act_empty, ht, Forms.single_apply_self, Pi.zero_apply, map_zero, add_zero] at this
  exact one_ne_zero (congrArg Prod.fst this)

/-- The factorization of zero by the differential `1`. -/
def contractibleObject : EquivariantFactorization space 0 :=
  swapObject isRegularChar_mu isRegularChar_one (fun _ => 1) 0 (fun _ => mul_zero _)
    space.ring.one_mem space.ring.zero_mem (fun s z => ⟨by simp [muChar, strongIncl], by simp⟩)
    (fun _ _ => ⟨rfl, rfl⟩) fun t => ⟨by simp [muChar, rootSubgroup], rfl⟩

/-- A constant differential that exchanges the summands is allowed. -/
theorem constant_differential_is_object :
    ∃ X : EquivariantFactorization space 0,
      IsModel X (charRep muChar 1) evenOdd (Forms.single ∅ (swapField (fun _ => 1) 0)) :=
  ⟨contractibleObject, LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The factorization of zero on the zero space. -/
def nullObject : EquivariantFactorization space 0 :=
  EquivariantFactorization.ofStrict space _ (1 : Representation ℂ H PUnit.{1})
    (fun v => const_mem_regularMaps v) LinearMap.id (fun _ => rfl) (fun _ _ => rfl) 0
    (fun _ => Submodule.zero_mem _) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    fun _ _ => rfl

/-- The contractible factorization is homotopy equivalent to the factorization on the zero space. -/
theorem contractible_iso_null :
    Nonempty ((Quotient.functor EquivariantFactorization.homotopic).obj contractibleObject ≅
      (Quotient.functor EquivariantFactorization.homotopic).obj nullObject) := by
  have h₀ (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] :
      (0 : space.Field W W') = Forms.single ∅ 0 := funext fun T => (ite_self _).symm
  refine EquivariantFactorization.nonempty_iso_of_strictRetract
    (fun T hT => Forms.single_apply_ne hT _) (zeroHom _ _) (zeroHom _ _) (h₀ _ _) (h₀ _ _)
    (fun _ _ => rfl)
    (fun _ => (LinearMap.snd ℂ ℂ ℂ).prod 0) (fun v => const_mem_regularMaps ((v.2, 0) : ℂ × ℂ))
    (fun z (v : ℂ × ℂ) => ?_) (fun g z (v : ℂ × ℂ) => ?_) fun z (v : ℂ × ℂ) => ?_
  · show evenOdd ((v.2, 0) : ℂ × ℂ) = -((evenOdd v).2, 0)
    simp [evenOdd]
  · show (((1 : ℂˣ) * v.2, 0) : ℂ × ℂ) = (g.2.2.2 : ℂ)⁻¹ • (muChar g * v.2, ((1 : ℂˣ) : ℂ) * 0)
    simp [muChar]
  · have hD : contractibleObject.diff ∅ = swapField (fun _ => 1) 0 :=
      Forms.single_apply_self (∅ : Finset (Root 2 1)) _
    have key : v - 0 = swapField (fun _ => 1) 0 z (v.2, 0) +
      ((swapField (fun _ => 1) 0 z v).2, 0) := by simp
    exact key.trans (by rw [hD]; rfl)

/-- A unit in the differential makes the identity homotopic to zero. -/
theorem id_homotopic_zero :
    EquivariantFactorization.homotopic (𝟙 contractibleObject)
      (zeroHom contractibleObject contractibleObject) := by
  obtain ⟨e⟩ := contractible_iso_null
  refine (Quotient.functor_map_eq_iff _ _ _).1 ((cancel_epi e.inv).1 ?_)
  obtain ⟨f, hf⟩ := (Quotient.functor _).map_surjective (e.inv ≫ (Quotient.functor _).map (𝟙 _))
  obtain ⟨g, hg⟩ := (Quotient.functor _).map_surjective
    (e.inv ≫ (Quotient.functor _).map (zeroHom _ _))
  rw [← hf, ← hg]
  exact congrArg _ (EquivariantFactorization.Hom.ext (funext fun T => funext fun z =>
    LinearMap.ext fun (w : PUnit) => (map_zero (f.field T z)).trans (map_zero (g.field T z)).symm))

/-- Homotopic maps, and those alone, become equal in the homotopy category. -/
theorem homotopyCategory_eq_iff :
    (Quotient.functor _).map (𝟙 contractibleObject) =
        ((Quotient.functor _).map (zeroHom _ _) : ((Quotient.functor _).obj contractibleObject :
          LargeHomotopyCategory space 0) ⟶
            (Quotient.functor _).obj contractibleObject) ∧
      (Quotient.functor _).map (𝟙 plainObject) ≠
        ((Quotient.functor _).map (zeroHom _ _) : ((Quotient.functor _).obj plainObject :
          LargeHomotopyCategory space 0) ⟶ (Quotient.functor _).obj plainObject) :=
  ⟨(Quotient.functor_map_eq_iff _ _ _).2 id_homotopic_zero,
    fun h => id_not_homotopic_zero ((Quotient.functor_map_eq_iff _ _ _).1 h)⟩

/-- The morphisms of the homotopy category are the classes of maps: every morphism is the class of a
map, and two maps have the same class exactly when they are homotopic. -/
theorem homotopyCategory_hom_eq_classes {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (graded split : Bool)
    (X Y : EquivariantFactorization S F graded split) :
    (∀ φ : ((Quotient.functor _).obj X : LargeHomotopyCategory S F graded split) ⟶
        (Quotient.functor _).obj Y,
      ∃ f : EquivariantFactorization.Hom X Y, (Quotient.functor _).map f = φ) ∧
    ∀ f g : EquivariantFactorization.Hom X Y,
      (Quotient.functor (EquivariantFactorization.homotopicOf graded)).map (X := X) (Y := Y) f =
          (Quotient.functor (EquivariantFactorization.homotopicOf graded)).map (X := X) (Y := Y) g ↔
        EquivariantFactorization.homotopicOf graded (X := X) (Y := Y) f g :=
  ⟨fun φ => (Quotient.functor _).map_surjective φ, fun _ _ => Quotient.functor_map_eq_iff _ _ _⟩

/-- The contractible example as an object of the homotopy category. -/
def contractibleClass : LargeHomotopyCategory space 0 :=
  (Quotient.functor _).obj contractibleObject

/-- In the homotopy category the identity of a contractible object is the zero map. -/
theorem contractibleClass_id :
    𝟙 contractibleClass =
      (Quotient.functor _).map (zeroHom contractibleObject contractibleObject) :=
  ((Quotient.functor _).map_id contractibleObject).symm.trans homotopyCategory_eq_iff.1

/-- Every map to the shift by the weight of `μ` has no component of degree zero: maps have
degree zero. -/
theorem hom_degree_zero (f : plainObject ⟶ constantObject muChar isRegularChar_mu
    fun _ => by simp [muChar, rootSubgroup]) (v : ℂ × ℂ) :
    f.field ∅ (((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ)) : space.Point) v = (0 : ℂ × ℂ) := by
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let μ : ℂˣ := Units.mk0 2 (by norm_num)
  let s : StrongGroup Unit 2 1 := (1, 1, (1, μ))
  have hp : strongIncl Unit 2 1 s • p = p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [smul_fst]; simp [p]
    · rw [smul_snd]; simp [p]
    · rw [smul_vec]; funext i; simp [p, Matrix.mulVec, dotProduct]
  have h := f.homogeneous.equivariant s ∅ p v
  rw [hp, monomialWeight_empty] at h
  have h1 : plainObject.rep (strongIncl Unit 2 1 s) v = v := Prod.ext (one_mul _) (one_mul _)
  rw [h1] at h
  let q : ℂ × ℂ := f.field ∅ p v
  have h' : q = ((1 : ℂ) * (2 : ℂ) ^ (0 : ℤ)) •
      charRep muChar muChar (strongIncl Unit 2 1 s) q := h
  show q = 0
  simp [muChar, strongIncl, s, μ, Prod.ext_iff] at h'
  exact Prod.ext (show q.1 = 0 by linear_combination -h'.1)
    (show q.2 = 0 by linear_combination -h'.2)

/-- A map may have a component on a root, and then no component of degree zero: a correction that
lifts nothing of the underlying map. -/
theorem correction_map_exists :
    ∃ (χ : H →* ℂˣ) (hχ : IsRegularChar χ) (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1)
      (f : constantObject χ hχ hu ⟶ plainObject),
      ∀ z, (f.field {root} z ((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = (0, 1) ∧ f.field ∅ z = 0 := by
  let χ : H →* ℂˣ := entryChar 1 * (entryChar 0)⁻¹ * muChar⁻¹
  have hχ : IsRegularChar χ := by
    have := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (mem_groupRing_entry 1 1)
      (mem_groupRing_entry_inv 0)) mem_groupRing_mu_inv
    show (fun h => (χ h : ℂ)) ∈ _
    convert this using 1
    funext h
    simp [χ, muChar, entryChar_apply]
  have hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1 := fun t => by
    simp only [χ, MonoidHom.mul_apply, MonoidHom.inv_apply, entryChar_root, one_mul, inv_one]
    simp [muChar, rootSubgroup]
  let L : space.Field (ℂ × ℂ) (ℂ × ℂ) :=
    Forms.single {root} fun _ => LinearMap.prod 0 (LinearMap.fst ℂ ℂ ℂ)
  have h0 : L ∅ = 0 := Forms.single_apply_ne (Finset.singleton_ne_empty _).symm _
  have h1 : L {root} = fun _ => LinearMap.prod 0 (LinearMap.fst ℂ ℂ ℂ) :=
    Forms.single_apply_self _ _
  have hL : space.IsHomogeneous (charRep χ χ) evenOdd (charRep 1 1) evenOdd 0 L :=
    { regular := fun T v => by
        rcases forms_cases T with rfl | rfl
        · simp only [h0]
          exact Submodule.zero_mem _
        · simp only [h1]
          exact const_mem_regularMaps _
      parity := fun T z v => by
        rcases forms_cases T with rfl | rfl <;> simp [h0, h1, evenOdd]
      equivariant := fun s T z v => by
        rcases forms_cases T with rfl | rfl
        · ext <;> simp [h0]
        · have hw : monomialWeight Unit {root} s = rootWeight Unit root s := by
            simp [monomialWeight]
          simp only [h1, hw]
          ext <;> simp [χ, rootWeight, root, strongIncl, entryChar_apply, muChar] }
  let X := constantObject χ hχ hu
  have hX (m : Finset (Root 2 1) → space.Point → X.carrier) (z) : X.total m ∅ z = 0 := by
    show space.ce X.rep m ∅ z + space.act _ _ X.diff m ∅ z = 0
    rw [(ce_apply _ m z).1, act_empty, diff_constantObject]
    simp
  have hY : ∀ (m : Finset (Root 2 1) → space.Point → plainObject.carrier), m ∅ = 0 →
      plainObject.total m = 0 := fun m hm => funext fun T => funext fun z => by
    show space.ce plainObject.rep m T z + space.act _ _ plainObject.diff m T z = 0
    rcases forms_cases T with rfl | rfl
    · rw [(ce_apply _ m z).1, act_empty, diff_constantObject]
      simp
    · rw [(ce_apply _ m z).2, act_root, hm, diff_constantObject, diff_constantObject_root,
        BorelSpace.lie_zero]
      simp
  refine ⟨χ, hχ, hu, ⟨L, hL, fun m _ => ?_⟩, fun z => ⟨?_, congrFun h0 z⟩⟩
  · refine Eq.trans ?_ (hY _ (funext fun z =>
      (act_empty _ _ L m z).trans (by rw [h0]; exact LinearMap.zero_apply _))).symm
    funext T z
    rcases forms_cases T with rfl | rfl
    · exact (act_empty _ _ L _ z).trans (by rw [h0]; exact LinearMap.zero_apply _)
    · refine (act_root _ _ L _ z).trans ?_
      rw [h0, hX]
      exact (congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero _)
  · show L {root} z ((1 : ℂ), (0 : ℂ)) = _
    rw [h1]
    simp

theorem isRegularChar_entry : IsRegularChar (entryChar 0) := mem_groupRing_entry 0 0

/-- Multiplication by a coordinate that the unipotent radical moves is not a map. -/
theorem moving_is_not_map
    (f : plainObject ⟶ constantObject (entryChar 0) isRegularChar_entry
      fun t => entryChar_root 0 t) :
    f.field ≠ Forms.single ∅ fun z => z.2.2 0 • (LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) := by
  intro hf
  let v : plainObject.carrier := ((1 : ℂ), (0 : ℂ))
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (1 : ℂ))
  have hu : ∀ t, entryChar 0 (rootSubgroup (G := Unit) root t) = 1 ∧
      entryChar 0 (rootSubgroup (G := Unit) root t) = 1 :=
    fun t => ⟨entryChar_root 0 t, entryChar_root 0 t⟩
  have h := congrFun (congrFun (f.comm _
    (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps v))) {root}) p
  have hA : plainObject.total (Forms.single ∅ fun _ => v) {root} p = 0 := by
    show space.ce plainObject.rep _ {root} p + space.act _ _ plainObject.diff _ {root} p = 0
    rw [(ce_apply _ _ p).2, act_root, Forms.single_apply_self, diff_constantObject]
    show space.lie (charRep 1 1) root (fun _ => v) p + _ = 0
    rw [lie_const entryChar_one_root, diff_constantObject_root]
    show (0 : ℂ × ℂ) + (evenOdd 0 + 0) = 0
    simp
  rw [act_root, hA, hf, Forms.single_apply_ne (Finset.singleton_ne_empty root), Pi.zero_apply] at h
  simp only [map_zero] at h
  have hB : ∀ m, (constantObject (entryChar 0) isRegularChar_entry
      fun t => entryChar_root 0 t).total m {root} p =
      space.lie (charRep (entryChar 0) (entryChar 0)) root (m ∅) p := fun m => by
    show space.ce _ m {root} p + space.act _ _ _ m {root} p = _
    rw [(ce_apply _ _ p).2, act_root, diff_constantObject, diff_constantObject_root]
    simp
    rfl
  rw [hB] at h
  have he : space.act plainObject.sign evenOdd
      (Forms.single ∅ fun z => z.2.2 0 • (LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ))
      (Forms.single ∅ fun _ => v) ∅ = fun z => ((1 * z.2.2 0, 0 * z.2.2 0) : ℂ × ℂ) := by
    funext z
    rw [act_empty]
    erw [Forms.single_apply_self, Forms.single_apply_self]
    show z.2.2 0 • ((1 : ℂ), (0 : ℂ)) = _
    ext <;> simp
  have h' : (0 : ℂ × ℂ) = space.lie (charRep (entryChar 0) (entryChar 0)) root
      (space.act plainObject.sign evenOdd
        (Forms.single ∅ fun z => z.2.2 0 • (LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ))
        (Forms.single ∅ fun _ => v) ∅) p := Eq.trans (by
      erw [map_zero, map_zero]
      exact (add_zero _).symm) h
  rw [he, lie_vec_zero hu] at h'
  simpa [p] using congrArg Prod.fst h'

/-- The representation of an endless chain of extensions. -/
def chainRep : Representation ℂ H (ℕ →₀ ℂ) where
  toFun h := Finsupp.lsum ℂ fun k =>
    (((entryChar 0 * (entryChar 1)⁻¹) h : ℂˣ) : ℂ) ^ k • Finsupp.lsingle k
  map_one' := by ext k; simp
  map_mul' g h := by
    refine Finsupp.lhom_ext fun k c => ?_
    rw [Module.End.mul_apply]
    simp only [map_mul, Units.val_mul, mul_pow, Finsupp.lsum_single, LinearMap.smul_apply,
      Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_assoc]

/-- An endless chain of corrections has no finite filtration. -/
theorem chain_is_not_object :
    ¬∃ X : EquivariantFactorization space 0, IsModel X chainRep LinearMap.id
      (Forms.single {root} fun _ => Finsupp.lmapDomain ℂ ℂ fun k => k + 1) := by
  rintro ⟨X, e, -, -, hd⟩
  obtain ⟨N, Φ, h0, hN, -, -, -, hraise⟩ := X.filtered
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  have h : ∀ k, e.symm (Finsupp.single k 1) ∈ Φ k := by
    intro k
    induction k with
    | zero => rw [h0]; exact Submodule.mem_top
    | succ k ih =>
      have := hraise {root} (Finset.singleton_ne_empty root) p k _ ih
      convert this using 1
      refine e.injective ?_
      rw [hd, e.apply_symm_apply, e.apply_symm_apply, Forms.single_apply_self,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have := h N
  rw [hN, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, Finsupp.single_eq_zero] at this
  exact one_ne_zero this

section Line

/-- The group of the line: two scalings and no copy of the Borel subgroup. -/
abbrev LineGroup : Type := EquivGroup Unit 1 0

/-- The coordinate ring of the line. -/
def lineRing : Subalgebra ℂ (ℂ → ℂ) :=
  Algebra.adjoin ℂ {fun z => z}

/-- The action `(λ, μ) z = μ² z`. -/
abbrev lineAction : MulAction LineGroup ℂ where
  smul h z := (h.2.2.2 : ℂ) ^ 2 * z
  one_smul z := by
    show ((1 : ℂˣ) : ℂ) ^ 2 * z = z
    simp
  mul_smul g h z := by
    show ((g.2.2.2 * h.2.2.2 : ℂˣ) : ℂ) ^ 2 * z = _ ^ 2 * (_ ^ 2 * z)
    simp [mul_pow, mul_assoc]

/-- The line. -/
abbrev line : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 0 where
  Point := ℂ
  action := lineAction
  ring := lineRing
  variety := isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
    (fun _ _ h => h _ rfl) fun χ => ⟨χ ⟨_, Algebra.subset_adjoin rfl⟩, by rintro _ rfl; rfl⟩
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := hx
      have hm : (fun h : LineGroup => (h.2.2.2 : ℂ)) ∈
          equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 0 :=
        Algebra.subset_adjoin (Or.inr
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      have hz : (fun z : ℂ => z) ∈ lineRing := Algebra.subset_adjoin (Set.mem_singleton _)
      exact Subalgebra.mul_mem _ (fst_mem_prodRing (R' := lineRing) (pow_mem hm 2))
        (snd_mem_prodRing (R := equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 0) hz)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

attribute [local instance] lineAction

/-- The potential `z` of the line. -/
def coordinate : line.Point → ℂ := fun z => z

/-- The representation on `ℂ × ℂ` of weights `μ ^ a` and `μ ^ b`. -/
def weightRep (a b : ℤ) : Representation ℂ LineGroup (ℂ × ℂ) where
  toFun h := LinearMap.prodMap ((h.2.2.2 : ℂ) ^ a • LinearMap.id) ((h.2.2.2 : ℂ) ^ b • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_zpow]

/-- The parity of which the first summand is the even one. -/
def lineParity : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- The operator `(u, v) ↦ (f z * v, c * u)`. -/
def lineOperator (f : ℂ → ℂ) (c : ℂ) : line.Field (ℂ × ℂ) (ℂ × ℂ) := fun _ z =>
  LinearMap.prod (f z • LinearMap.snd ℂ ℂ ℂ) (c • LinearMap.fst ℂ ℂ ℂ)

/-- A factorization on the line is given by the representation and the operator. -/
def IsLineModel {F : line.Point → ℂ} (X : EquivariantFactorization line F)
    (ρ : Representation ℂ LineGroup (ℂ × ℂ)) (d : line.Field (ℂ × ℂ) (ℂ × ℂ)) : Prop :=
  ∃ e : X.carrier ≃ₗ[ℂ] ℂ × ℂ, (∀ h w, e (X.rep h w) = ρ h (e w)) ∧
    (∀ w, e (X.sign w) = lineParity (e w)) ∧ ∀ T z w, e (X.diff T z w) = d T z (e w)

theorem no_line_root (T : Finset (Root 1 0)) : T = ∅ :=
  Finset.eq_empty_of_forall_notMem fun a _ => Fin.elim0 a.copy

theorem line_ce {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ LineGroup W)
    (m : Finset (Root 1 0) → line.Point → W) : line.ce ρ m = 0 := by
  have : IsEmpty (Root 1 0) := ⟨fun a => Fin.elim0 a.copy⟩
  simp [BorelSpace.ce, BorelSpace.ceOn, Finset.univ_eq_empty]

theorem line_act {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (d : line.Field W W')
    (m : Finset (Root 1 0) → line.Point → W) (T : Finset (Root 1 0)) (z : line.Point) :
    line.act σ σ' d m T z = d ∅ z (m ∅ z) := by
  rw [no_line_root T]
  simp [BorelSpace.act, Forms.mul]

theorem isRationalRep_weightRep_nat (a b : ℕ) :
    IsRationalRep (⊤ : Subalgebra ℂ (Unit → ℂ)) (weightRep a b) := fun v => by
  have hm : (fun h : LineGroup => (h.2.2.2 : ℂ)) ∈
      equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 0 :=
    Algebra.subset_adjoin (Or.inr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have := add_mem (smul_vec_mem_regularMaps (pow_mem hm a) ((v.1, 0) : ℂ × ℂ))
    (smul_vec_mem_regularMaps (pow_mem hm b) ((0, v.2) : ℂ × ℂ))
  convert this using 1
  funext h
  ext <;> simp [weightRep]

theorem regular_lineOperator {f : ℂ → ℂ} (hf : f ∈ lineRing) (c : ℂ) (T : Finset (Root 1 0))
    (v : ℂ × ℂ) : (fun z => lineOperator f c T z v) ∈ regularMaps line.ring (ℂ × ℂ) := by
  have := add_mem (smul_vec_mem_regularMaps hf ((v.2, 0) : ℂ × ℂ))
    (const_mem_regularMaps (R := lineRing) ((0, c * v.1) : ℂ × ℂ))
  convert this using 1
  funext z
  ext <;> simp [lineOperator]

/-- The rank two factorization with the operator `(u, v) ↦ (f v, c u)` of `F = c f`. -/
def lineObject (f : ℂ → ℂ) (hf : f ∈ lineRing) (c : ℂ) {F : line.Point → ℂ}
    (hF : ∀ z, c * f z = F z) (hs : ∀ (μ : ℂˣ) z, f ((μ : ℂ) ^ 2 * z) = (μ : ℂ) ^ 2 * f z) :
    EquivariantFactorization line F where
  carrier := ℂ × ℂ
  rep := weightRep 1 0
  rational := isRationalRep_weightRep_nat 1 0
  sign := lineParity
  sign_sign v := by simp [lineParity]
  sign_rep h v := by simp [lineParity, weightRep]
  diff := lineOperator f c
  homogeneous :=
    { regular := fun T v => regular_lineOperator hf c T v
      parity := fun T z v => by simp [no_line_root T, lineParity, lineOperator]
      equivariant := fun s T z v => by
        show lineOperator f c T (((s.2.2.2 : ℂ)) ^ 2 * z) _ = _
        ext <;> simp [no_line_root T, lineOperator, weightRep, strongIncl, hs] <;> ring }
  filtered := exists_filtration ⊥ (by simp) (by simp) (fun T hT => absurd (no_line_root T) hT)
    fun T hT => absurd (no_line_root T) hT
  total_total m _ := by
    funext T z
    simp [BorelSpace.totalOp, line_ce, line_act, no_line_root T, lineOperator,
      BorelSpace.potentialMul, ← hF]
    ext <;> simp <;> ring
  diff_of_copy_ne _ _ := fun ⟨a, _⟩ => a.copy.elim0

/-- With no copy of the Borel subgroup the factorizations are the ordinary graded ones: the
coordinate of degree `t²` is factorised as `z · 1`. -/
theorem line_object_exists : ∃ X : EquivariantFactorization line coordinate,
    IsLineModel X (weightRep 1 0) (lineOperator (fun z => z) 1) :=
  ⟨lineObject (fun z => z) (Algebra.subset_adjoin rfl) 1 (fun _ => one_mul _) fun _ _ => rfl,
    LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem line_square {F : line.Point → ℂ} (X : EquivariantFactorization line F) (z : line.Point)
    (w : X.carrier) : X.diff ∅ z (X.diff ∅ z w) = F z • w := by
  simpa [BorelSpace.totalOp, line_ce, line_act, BorelSpace.potentialMul,
    Forms.single_apply_self] using congrFun (congrFun (X.total_total _
      (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps w))) ∅) z

/-- A map commutes with the differentials. -/
theorem line_hom_comm {F : line.Point → ℂ} {X Y : EquivariantFactorization line F} (f : X ⟶ Y)
    (z : line.Point) (w : X.carrier) :
    f.field ∅ z (X.diff ∅ z w) = Y.diff ∅ z (f.field ∅ z w) := by
  simpa [EquivariantFactorization.total, BorelSpace.totalOp, line_ce, line_act,
    Forms.single_apply_self] using congrFun (congrFun (f.comm _
      (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps w))) ∅) z

/-- Maps have degree zero: none but zero goes at the origin to the shift by `t²`. -/
theorem line_hom_degree (X Y : EquivariantFactorization line 0)
    (hX : IsLineModel X (weightRep 0 0) 0) (hY : IsLineModel Y (weightRep 2 2) 0) (f : X ⟶ Y)
    (w : X.carrier) : f.field ∅ (0 : ℂ) w = 0 := by
  obtain ⟨e, he, -, -⟩ := hX
  obtain ⟨e', he', -, -⟩ := hY
  let μ : ℂˣ := Units.mk0 2 two_ne_zero
  let s : StrongGroup Unit 1 0 := (1, 1, (1, μ))
  have h := f.homogeneous.equivariant s ∅ (0 : ℂ) w
  rw [show X.rep (strongIncl Unit 1 0 s) w = w from e.injective (by simp [he, weightRep])] at h
  have hp : strongIncl Unit 1 0 s • (0 : ℂ) = (0 : ℂ) := mul_zero _
  rw [hp, monomialWeight_empty] at h
  have h' := congrArg e' h
  simp [he', weightRep, strongIncl, s, μ, Prod.ext_iff] at h'
  refine e'.injective (Prod.ext ?_ ?_) <;> simp only [map_zero, Prod.fst_zero, Prod.snd_zero]
  · linear_combination (-1 / 3 : ℂ) * h'.1
  · linear_combination (-1 / 3 : ℂ) * h'.2

/-- Maps vary over the space: multiplication by the coordinate, of degree `t²`, is a map to the
shift by `t²`, so a nonzero map need not be constant. -/
theorem line_hom_coordinate (X Y : EquivariantFactorization line 0)
    (hX : IsLineModel X (weightRep 0 0) 0) (hY : IsLineModel Y (weightRep 2 2) 0) :
    ∃ f : X ⟶ Y, f.field ∅ (1 : ℂ) ≠ 0 := by
  obtain ⟨e, he, hσ, hd⟩ := hX
  obtain ⟨e', he', hσ', hd'⟩ := hY
  have hz : (fun z : ℂ => z) ∈ lineRing := Algebra.subset_adjoin (Set.mem_singleton _)
  refine ⟨{ field := fun _ z => z • (e'.symm.toLinearMap ∘ₗ e.toLinearMap)
            homogeneous := ⟨fun T w => smul_vec_mem_regularMaps hz _,
              fun T z w => e'.injective ?_, fun s T z w => e'.injective ?_⟩
            comm := fun m _ => funext fun T => funext fun z => e'.injective ?_ }, fun h => ?_⟩
  · simp [no_line_root T, hσ, hσ', lineParity]
  · show e' ((((s.2.2.2 : ℂ)) ^ 2 * z) • _) = _
    simp [no_line_root T, he, he', weightRep, strongIncl]
    ext <;> simp <;> ring
  · simp [EquivariantFactorization.total, BorelSpace.totalOp, line_ce, line_act, no_line_root T,
      hd, hd']
  · have := congrArg e' (LinearMap.congr_fun h (e.symm (1, 0)))
    simp at this

/-- A unit in the differential makes the identity homotopic to zero, by the anticommutator. -/
theorem line_id_homotopic_zero (X : EquivariantFactorization line 0)
    (hX : IsLineModel X (weightRep 1 0) (lineOperator 0 1)) (g : X ⟶ X) (hg : g.field = 0) :
    EquivariantFactorization.homotopic (𝟙 X) g := by
  obtain ⟨e, he, hσ, hd⟩ := hX
  let h : line.Field X.carrier X.carrier := fun _ _ =>
    e.symm.toLinearMap ∘ₗ lineOperator (fun _ => 1) 0 ∅ (0 : ℂ) ∘ₗ e.toLinearMap
  refine ⟨h, ⟨fun T w => const_mem_regularMaps _, fun T z w => e.injective ?_,
    fun s T z w => e.injective ?_⟩, fun m _ => funext fun T => funext fun z => e.injective ?_⟩
  · simp [h, no_line_root T, hσ, lineParity, lineOperator]
  · simp [h, no_line_root T, he, weightRep, strongIncl, lineOperator]
  · simp [EquivariantFactorization.total, BorelSpace.totalOp, line_ce, line_act, no_line_root T,
      EquivariantFactorization.id_field, hg, BorelSpace.idField, Forms.single_apply_self, h, hd,
      lineOperator]

/-- In the homotopy category the contractible object of the line has only one endomorphism. -/
theorem line_isContractible (X : EquivariantFactorization line 0)
    (hX : IsLineModel X (weightRep 1 0) (lineOperator 0 1)) : X.IsContractible := by
  let z : X ⟶ X := ⟨0, BorelSpace.isHomogeneous_zero _, fun m _ => by simp⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := (Quotient.functor _).map_surjective a
  obtain ⟨g, rfl⟩ := (Quotient.functor _).map_surjective b
  have hz : (Quotient.functor EquivariantFactorization.homotopic).map z =
      𝟙 ((Quotient.functor _).obj X) := by
    rw [(Quotient.functor_map_eq_iff _ _ _).2
      (EquivariantFactorization.homotopic_symm (line_id_homotopic_zero X hX z rfl))]
    exact (Quotient.functor _).map_id X
  have key : f ≫ z = g ≫ z := EquivariantFactorization.Hom.ext (by
    simp only [EquivariantFactorization.comp_field]
    simp [z, BorelSpace.compField])
  calc _ = (Quotient.functor EquivariantFactorization.homotopic).map (f ≫ z) := by
          rw [Functor.map_comp, hz]; exact (Category.comp_id _).symm
    _ = (Quotient.functor _).map (g ≫ z) := by rw [key]
    _ = _ := by rw [Functor.map_comp, hz]; exact Category.comp_id _

/-- Without a differential the identity of a factorization on the line is not homotopic to zero:
not every factorization is contractible. -/
theorem line_not_isContractible (X : EquivariantFactorization line 0)
    (hX : IsLineModel X (weightRep 1 0) (lineOperator 0 0)) : ¬X.IsContractible := by
  obtain ⟨e, he, -, hd⟩ := hX
  intro h
  let z : X ⟶ X := ⟨0, BorelSpace.isHomogeneous_zero _, fun m _ => by simp⟩
  have h' := h.elim ((Quotient.functor _).map (𝟙 X)) ((Quotient.functor _).map z)
  obtain ⟨k, -, ek⟩ := (Quotient.functor_map_eq_iff _ _ _).1 h'
  let u : X.carrier := e.symm (1, 0)
  have hzero : X.diff ∅ (0 : ℂ) = 0 := LinearMap.ext fun w => e.injective (by
    simp [hd, lineOperator])
  have h₁ := congrFun (congrFun (ek _ (BorelSpace.single_mem_cochains ∅
    (const_mem_regularMaps u))) ∅) (0 : ℂ)
  simp [EquivariantFactorization.total, BorelSpace.totalOp, line_ce, line_act,
    Forms.single_apply_self, EquivariantFactorization.id_field, z, BorelSpace.idField, hzero, u]
    at h₁

end Line

/-- The inverse square of the root. -/
def slopeChar : H →* ℂˣ :=
  (entryChar 1 * (entryChar 0)⁻¹) ^ 2

theorem isRegularChar_slope : IsRegularChar slopeChar := by
  have h : (fun h => (slopeChar h : ℂ)) =
      fun h => ((entryChar 1 h : ℂ) * (entryChar 0 h : ℂ)⁻¹) ^ 2 := by simp [slopeChar]
  rw [IsRegularChar, h]
  exact pow_mem (Subalgebra.mul_mem _ (mem_groupRing_entry 1 1) (mem_groupRing_entry_inv 0)) 2

/-- The line on which the group acts by this character. -/
def slopeLine : BorelSpace Unit R 2 1 where
  Point := ℂ
  action := MulAction.compHom ℂ slopeChar
  ring := lineRing
  variety := line.variety
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := hx
      exact Subalgebra.mul_mem _ (fst_mem_prodRing (R' := lineRing) isRegularChar_slope)
        (snd_mem_prodRing (Algebra.subset_adjoin (Set.mem_singleton _)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- On the standard representation, a correction of square zero that lowers the weights raises a
filtration by subspaces, but none by subrepresentations. -/
theorem lowering_is_not_object :
    ¬∃ (X : EquivariantFactorization slopeLine 0) (e : X.carrier ≃ₗ[ℂ] (Fin 2 → ℂ)),
      (∀ h w, e (X.rep h w) =
        ((h.2.1 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec (e w)) ∧
      ∀ (z : ℂ) w, e (X.diff {root} z w) = ![0, z * e w 0] := by
  rintro ⟨X, e, hr, hd⟩
  obtain ⟨N, Φ, h0, hN, -, hρ, -, hraise⟩ := X.filtered
  have h : ∀ k, e.symm ![1, 0] ∈ Φ k := fun k => by
    induction k with
    | zero => rw [h0]; exact Submodule.mem_top
    | succ k ih =>
      have h₁ := hraise {root} (Finset.singleton_ne_empty root) (1 : ℂ) k _ ih
      convert sub_mem (hρ (k + 1) (rootSubgroup root 1) _ h₁) h₁ using 1
      refine e.injective ?_
      rw [map_sub, hr, hd, e.apply_symm_apply]
      ext i
      fin_cases i <;> simp [rootSubgroup, root, Matrix.mulVec, dotProduct, Matrix.transvection]
  have := h N
  rw [hN, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
  simpa using congrFun this 0

section Underlying

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded split : Bool}

theorem ce_empty {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (m : Finset (Root n ℓ) → S.Point → W)
    (z : S.Point) : S.ce ρ m ∅ z = 0 := by
  simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, BorelSpace.bracketForm,
    Pi.sub_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [Forms.ext_apply]

theorem act_at_empty {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (d : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) :
    S.act σ σ' d m ∅ z = d ∅ z (m ∅ z) := by
  simp [BorelSpace.act, Forms.mul]

/-- The Lie derivatives in the total of a factorization exist on all cochains and are unique, so no
arbitrary value enters. -/
theorem lie_eq_iff (X : EquivariantFactorization S F graded split) (a : Root n ℓ)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier)
    (T : Finset (Root n ℓ)) (f : S.Point → X.carrier) :
    S.lie X.rep a (m T) = f ↔ ∀ φ : Module.Dual ℂ (S.Point → X.carrier),
      HasDerivAt (fun t => φ fun z =>
        X.rep (rootSubgroup a t) (m T (rootSubgroup (G := G) a (-t) • z))) (φ f) 0 := by
  simp only [← rootSubgroup_inv]
  exact ⟨fun h => h ▸ hasDerivAt_curveDeriv (BorelSpace.curve_mem X.rational a (hm T)),
    curveDeriv_eq⟩

/-- Forgetting the corrections leaves an ordinary factorization: at every point the differential
squares to the potential. -/
theorem underlying_square (X : EquivariantFactorization S F graded split) (z : S.Point)
    (w : X.carrier) : X.diff ∅ z (X.diff ∅ z w) = F z • w := by
  have h := congrFun (congrFun (X.total_total _
    (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps w))) ∅) z
  simpa [BorelSpace.totalOp, ce_empty, act_at_empty, BorelSpace.potentialMul,
    Forms.single_apply_self] using h

/-- The degree zero component of a map commutes with these differentials. -/
theorem underlying_hom {X Y : EquivariantFactorization S F graded split} (f : X ⟶ Y) (z : S.Point)
    (w : X.carrier) : f.field ∅ z (X.diff ∅ z w) = Y.diff ∅ z (f.field ∅ z w) := by
  have h := congrFun (congrFun (f.comm _
    (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps w))) ∅) z
  simpa [EquivariantFactorization.total, BorelSpace.totalOp, ce_empty, act_at_empty,
    Forms.single_apply_self] using h

theorem comp_field_empty {X Y Z : EquivariantFactorization S F graded split} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : S.Point) (w : X.carrier) : (f ≫ g).field ∅ z w = g.field ∅ z (f.field ∅ z w) := by
  rw [EquivariantFactorization.comp_field]
  simp [BorelSpace.compField, Forms.mul]

/-- Where the potential does not vanish, the even part and the odd part have the same dimension. -/
theorem trace_sign (X : EquivariantFactorization S F graded split) {z : S.Point} (hz : F z ≠ 0) :
    LinearMap.trace ℂ X.carrier X.sign = 0 := by
  let D : Module.End ℂ X.carrier := X.diff ∅ z
  have hD : D * D = F z • 1 := LinearMap.ext (underlying_square X z)
  have hσ : X.sign * D = -(D * X.sign) := LinearMap.ext fun w => by
    simpa [D] using X.isTorusHomogeneous.2.1 ∅ z w
  have h := LinearMap.trace_mul_comm ℂ (X.sign * D) D
  rw [mul_assoc, hD, ← mul_assoc, ← neg_eq_iff_eq_neg.2 hσ, neg_mul, mul_assoc, hD, mul_smul_comm,
    mul_one, map_neg, map_smul] at h
  have h' : F z * LinearMap.trace ℂ X.carrier X.sign = 0 := by
    simp only [smul_eq_mul] at h
    linear_combination h / 2
  exact (mul_eq_zero.1 h').resolve_left hz

end Underlying

section Classes

open EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded split : Bool} {X Y : EquivariantFactorization S F graded split}

/-- The class of a factorization in the homotopy category. -/
abbrev classFunctor :
    EquivariantFactorization S F graded split ⥤ LargeHomotopyCategory S F graded split :=
  CategoryTheory.Quotient.functor _

/-- The zero map of any two factorizations. -/
def nullMap (X Y : EquivariantFactorization S F graded split) : X ⟶ Y where
  field := 0
  homogeneous := BorelSpace.IsHomogeneousIf.zero _
  comm m _ := by simp

/-- Two maps have the same class exactly when they are homotopic. -/
theorem classFunctor_map_eq_iff (f g : X ⟶ Y) :
    (classFunctor.map f : (classFunctor.obj X : LargeHomotopyCategory S F graded split) ⟶
      classFunctor.obj Y) = classFunctor.map g ↔ homotopicOf graded f g :=
  CategoryTheory.Quotient.functor_map_eq_iff _ _ _

/-- Homotopic maps are homotopic as maps of ordinary factorizations: at every point their parts
without forms differ by the anticommutator of the differentials with a linear map. -/
theorem homotopic_underlying {f g : X ⟶ Y} (hfg : homotopicOf graded f g) (z : S.Point) :
    ∃ k : X.carrier →ₗ[ℂ] Y.carrier, ∀ w,
      f.field ∅ z w - g.field ∅ z w = Y.diff ∅ z (k w) + k (X.diff ∅ z w) := by
  obtain ⟨h, -, e⟩ := hfg
  refine ⟨h ∅ z, fun w => ?_⟩
  have h' := congrFun (congrFun (e _
    (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps w))) ∅) z
  simpa [EquivariantFactorization.total, BorelSpace.totalOp, ce_empty, act_at_empty,
    Forms.single_apply_self] using h'

/-- Where the differential vanishes, the homotopy category does not collapse: the identity of the
class is not zero. -/
theorem classFunctor_id_ne {z : S.Point} (hD : X.diff ∅ z = 0) {w : X.carrier} (hw : w ≠ 0) :
    𝟙 (classFunctor.obj X : LargeHomotopyCategory S F graded split) ≠
      classFunctor.map (nullMap X X) := by
  intro h
  rw [← classFunctor.map_id] at h
  obtain ⟨k, hk⟩ := homotopic_underlying ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h) z
  have h' := hk w
  simp [hD, nullMap, EquivariantFactorization.id_field, BorelSpace.idField,
    Forms.single_apply_self] at h'
  exact hw h'

/-- In the homotopy category the factorization of zero by the zero differential has a nonzero
identity. -/
theorem plainClass_id_ne :
    𝟙 (classFunctor.obj plainObject : LargeHomotopyCategory space 0) ≠
      classFunctor.map (nullMap plainObject plainObject) :=
  classFunctor_id_ne (z := (((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ)) : space.Point))
    (congrFun (diff_constantObject 1 isRegularChar_one fun _ => rfl) _)
    (w := ((1 : ℂ), (0 : ℂ))) fun h => one_ne_zero (α := ℂ) (congrArg Prod.fst h)

/-- The Koszul factorization `x · y` is not contractible: its differential vanishes at the origin,
so the identity is not homotopic to zero. -/
theorem koszul_not_isContractible :
    ∃ X : EquivariantFactorization space (fun z => z.1 * z.2.1), ¬X.IsContractible := by
  obtain ⟨X, e, -, -, hd⟩ := koszul_is_object
  refine ⟨X, fun hs => classFunctor_id_ne
    (z := (((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ)) : space.Point))
    (w := e.symm ((1 : ℂ), (0 : ℂ))) (LinearMap.ext fun v => e.injective ?_) ?_
    (hs.elim _ _)⟩
  · refine (hd ∅ _ v).trans ?_
    rw [Forms.single_apply_self]
    show swapField (fun z => z.1) (fun z => z.2.1) _ (e v) = e 0
    rw [map_zero]
    refine Prod.ext ?_ ?_ <;> exact zero_mul _
  · intro h
    simpa using congrArg (fun v => (e v).1) h

/-- Isomorphism in the homotopy category is homotopy equivalence and no finer: the contractible
factorization is isomorphic there to the factorization on the zero space, and not before. -/
theorem contractibleClass_iso_null :
    Nonempty (contractibleClass ≅
      (classFunctor.obj nullObject : LargeHomotopyCategory space 0)) ∧
        IsEmpty (contractibleObject ≅ nullObject) := by
  refine ⟨contractible_iso_null, ⟨fun i => ?_⟩⟩
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let v : contractibleObject.carrier := ((1 : ℂ), (0 : ℂ))
  have h : Hom.field (𝟙 contractibleObject) ∅ p v = 0 := by
    rw [← i.hom_inv_id, comp_field_empty]
    exact (congrArg _ (Subsingleton.elim (α := PUnit) _ 0)).trans (map_zero _)
  rw [id_field, BorelSpace.idField, Forms.single_apply_self] at h
  exact one_ne_zero (congrArg Prod.fst h)

open OblomkovRozansky

/-- For the two copies of the Borel subgroup and the potential of Oblomkov and Rozansky the
category has at least two objects up to isomorphism: the unit and a crossing of two strands. -/
theorem configuration_classes_distinct :
    ∃ P Q : LargeHomotopyCategory (configurationSpace 2 2) (potential 2) (split := false),
      IsEmpty (P ≅ Q) := by
  obtain ⟨U, hU⟩ := exists_isUnitFactorization 2
  obtain ⟨X, hX⟩ := exists_isPositiveCrossing (n := 2) ⟨0, by decide⟩
  exact ⟨classFunctor.obj X, classFunctor.obj U,
    ClassesDistinct.isEmpty_iso_crossing_unit (Or.inr hX) hU⟩

/-- A Koszul factorization is determined up to homotopy by its rows: any two completions of the
Koszul complex of the unit are isomorphic in the homotopy category. -/
theorem koszul_completions_iso {m : ℕ}
    {U U' : MixedFactorization (configurationSpace m 2) (potential m)}
    (hU : IsUnitFactorization U) (hU' : IsUnitFactorization U') :
    Nonempty ((classFunctor.obj U :
      LargeHomotopyCategory (configurationSpace m 2) (potential m) (split := false)) ≅
        classFunctor.obj U') := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_unitRow m
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨unitRow a, unitRow_mem a⟩) hU hU'
    unitRowWeight_scalingElement
    (fun g => (congrFun coe_unitBottomCharacter _).symm.trans (unitBottomCharacter_mem.1 g))
    (fun a g => (congrFun (coe_unitRowCharacter a) _).symm.trans ((unitRowCharacter_mem a).1 g))
    hl (potential_mem_leftInvariants m)

end Classes

section Koszul

/-- The rank two factorization `(x, y)` of `x y`, with the two entries multiplied by `c` and
`c⁻¹`. -/
def koszulObject (c : ℂ) (hc : c ≠ 0) :
    EquivariantFactorization space (fun z => z.1 * z.2.1) :=
  swapObject isRegularChar_lam_mu isRegularChar_one (fun z => c * z.1) (fun z => c⁻¹ * z.2.1)
    (fun z => by field_simp) (space.ring.mul_mem (space.ring.algebraMap_mem c) fst_mem)
    (space.ring.mul_mem (space.ring.algebraMap_mem c⁻¹) snd_mem)
    (fun s z => ⟨by
      simp only [smul_fst, MonoidHom.one_apply, Units.val_one, MonoidHom.mul_apply,
        MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val]
      have h := s.2.2.1.ne_zero
      simp [lamChar, muChar, strongIncl]
      field_simp, by
      simp [smul_snd, lamChar, muChar, strongIncl]
      ring⟩)
    (fun t z => ⟨by simp [smul_fst, rootSubgroup], by simp [smul_snd, rootSubgroup]⟩)
    fun t => ⟨by simp [lamChar, muChar, rootSubgroup], rfl⟩

/-- The factorization `(x, y)` of `x y`. -/
abbrev koszulXY : EquivariantFactorization space (fun z => z.1 * z.2.1) :=
  koszulObject 1 one_ne_zero

theorem koszulObject_isModel (c : ℂ) (hc : c ≠ 0) :
    IsModel (koszulObject c hc) (charRep (lamChar ^ 2 * muChar) 1) evenOdd
      (Forms.single ∅ (swapField (fun z => c * z.1) fun z => c⁻¹ * z.2.1)) :=
  ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- An element of the torus that scales all coordinates by positive powers of `t`. -/
def scalingElement (t : ℂˣ) : StrongGroup Unit 2 1 :=
  (1, fun _ _ => t, (t⁻¹, t ^ 2))

theorem smul_scalingElement (t : ℂˣ) (z : space.Point) :
    strongIncl Unit 2 1 (scalingElement t) • z =
      ((t : ℂ) ^ 2 * z.1, (t : ℂ) ^ 2 * z.2.1, (t : ℂ) • z.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [smul_fst]; simp [scalingElement, strongIncl]
  · rw [smul_snd]
    simp [scalingElement, strongIncl, Units.val_inv_eq_inv_val, -mul_eq_mul_right_iff]
    field_simp
  · rw [smul_vec]
    funext i
    simp [scalingElement, strongIncl, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- A regular function is continuous along the scaling, also at `0`. -/
theorem continuous_scaling {a : space.Point → ℂ} (ha : a ∈ space.ring) (z : space.Point) :
    Continuous fun t : ℂ => a (t ^ 2 * z.1, t ^ 2 * z.2.1, t • z.2.2) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl) | ⟨i, rfl⟩
    · exact (continuous_pow 2).mul continuous_const
    · exact (continuous_pow 2).mul continuous_const
    · exact continuous_id.mul continuous_const
  | algebraMap c => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

/-- A regular function is a constant if it is of weight zero for the scaling, and zero if it is of
negative weight. -/
theorem eq_of_scaling {a : space.Point → ℂ} (ha : a ∈ space.ring) (j : ℕ)
    (h : ∀ (t : ℂˣ) z, (t : ℂ) ^ j * a (strongIncl Unit 2 1 (scalingElement t) • z) = a z)
    (z : space.Point) : a z = (0 : ℂ) ^ j * a ((0 : ℂ), (0 : ℂ), (0 : Fin 2 → ℂ)) := by
  have hc : Continuous fun t : ℂ => t ^ j * a (t ^ 2 * z.1, t ^ 2 * z.2.1, t • z.2.2) :=
    (continuous_pow j).mul (continuous_scaling ha z)
  have he : Set.EqOn (fun t : ℂ => t ^ j * a (t ^ 2 * z.1, t ^ 2 * z.2.1, t • z.2.2))
      (fun _ => a z) ({0}ᶜ : Set ℂ) := fun t ht => by
    have := h (Units.mk0 t ht) z
    rw [smul_scalingElement] at this
    exact this
  have := congrFun (hc.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const he) 0
  simpa using this.symm

theorem coordinate_regular {f : space.Point → ℂ × ℂ}
    (hf : f ∈ regularMaps space.ring (ℂ × ℂ)) :
    (fun z => (f z).1) ∈ space.ring ∧ (fun z => (f z).2) ∈ space.ring :=
  ⟨regularMaps_complex.1 (linearMap_comp_mem_regularMaps (LinearMap.fst ℂ ℂ ℂ) hf),
    regularMaps_complex.1 (linearMap_comp_mem_regularMaps (LinearMap.snd ℂ ℂ ℂ) hf)⟩

theorem monomialWeight_scaling (T : Finset (Root 2 1)) (t : ℂˣ) :
    (monomialWeight Unit T (scalingElement t) : ℂ) = ((t : ℂ) ^ 2)⁻¹ ^ T.card := by
  rcases forms_cases T with rfl | rfl
  · simp
  · simp [monomialWeight, rootWeight, scalingElement, Units.val_inv_eq_inv_val]

/-- A field between the carriers of two of these factorizations, in coordinates. -/
theorem scaling_entries {p : ℤ} {d : space.Field (ℂ × ℂ) (ℂ × ℂ)}
    (hd : space.IsHomogeneous (charRep (lamChar ^ 2 * muChar) 1) evenOdd
      (charRep (lamChar ^ 2 * muChar) 1) evenOdd p d) (T : Finset (Root 2 1)) (t : ℂˣ)
    (z : space.Point) (v : ℂ × ℂ) :
    d T (strongIncl Unit 2 1 (scalingElement t) • z) v =
      (((t : ℂ) ^ 2)⁻¹ ^ T.card * ((t : ℂ) ^ 2) ^ p) • d T z v := by
  have h := hd.equivariant (scalingElement t) T z v
  have e : ∀ w : ℂ × ℂ, charRep (lamChar ^ 2 * muChar) 1
      (strongIncl Unit 2 1 (scalingElement t)) w = w := fun w => by
    rw [charRep_apply]
    ext <;> simp [lamChar, muChar, strongIncl, scalingElement]
  rw [e, e, monomialWeight_scaling] at h
  simpa [scalingElement] using h

/-- A field of degree `p` and form degree `k` with `p < k` vanishes on these factorizations. -/
theorem field_eq_zero {p : ℤ} {d : space.Field (ℂ × ℂ) (ℂ × ℂ)}
    (hd : space.IsHomogeneous (charRep (lamChar ^ 2 * muChar) 1) evenOdd
      (charRep (lamChar ^ 2 * muChar) 1) evenOdd p d) (T : Finset (Root 2 1))
    (j : ℕ) (hj : (j : ℤ) + 1 = T.card - p) : d T = 0 := by
  funext z
  refine LinearMap.ext fun v => ?_
  obtain ⟨h₁, h₂⟩ := coordinate_regular (hd.regular T v)
  have hs : ∀ (t : ℂˣ) z, (t : ℂ) ^ (2 * (j + 1)) •
      d T (strongIncl Unit 2 1 (scalingElement t) • z) v = d T z v := fun t z => by
    rw [scaling_entries hd, smul_smul, pow_mul, ← zpow_natCast ((t : ℂ) ^ 2) (j + 1),
      inv_pow, ← zpow_natCast ((t : ℂ) ^ 2) T.card, ← zpow_neg,
      ← zpow_add₀ (pow_ne_zero 2 t.ne_zero), ← zpow_add₀ (pow_ne_zero 2 t.ne_zero),
      show ((j + 1 : ℕ) : ℤ) + (-(T.card : ℤ) + p) = 0 by omega, zpow_zero, one_smul]
  refine Prod.ext ?_ ?_
  · rw [eq_of_scaling h₁ _ (fun t z => congrArg Prod.fst (hs t z)) z]
    simp
  · rw [eq_of_scaling h₂ _ (fun t z => congrArg Prod.snd (hs t z)) z]
    simp

/-- Homotopic endomorphisms of `(x, y)` are equal: there is no field of degree `-1`. -/
theorem koszul_homotopic_iff (f g : koszulXY ⟶ koszulXY) :
    EquivariantFactorization.homotopic f g ↔ f = g := by
  refine ⟨?_, fun e => e ▸ EquivariantFactorization.homotopic_refl f⟩
  rintro ⟨h, hh, e⟩
  have h0 : h = 0 := by
    funext T
    exact field_eq_zero hh T T.card (by omega)
  refine EquivariantFactorization.Hom.ext (sub_eq_zero.1 ?_)
  refine BorelSpace.field_ext_of_const (σ := koszulXY.sign) (σ' := koszulXY.sign) fun v => ?_
  rw [e _ (BorelSpace.const_mem_cochains v), h0]
  simp

/-- Every endomorphism of `(x, y)` is a scalar. -/
theorem koszul_endomorphism (f : koszulXY ⟶ koszulXY) :
    ∃ c : ℂ, f.field = c • space.idField koszulXY.carrier := by
  let F₀ : space.Field (ℂ × ℂ) (ℂ × ℂ) := f.field
  have hh : space.IsHomogeneous (charRep (lamChar ^ 2 * muChar) 1) evenOdd
      (charRep (lamChar ^ 2 * muChar) 1) evenOdd 0 F₀ := f.homogeneous
  have hconst : ∀ z v, F₀ ∅ z v = F₀ ∅ ((0 : ℂ), (0 : ℂ), (0 : Fin 2 → ℂ)) v := fun z v => by
    obtain ⟨h₁, h₂⟩ := coordinate_regular (hh.regular ∅ v)
    refine Prod.ext ?_ ?_
    · simpa using eq_of_scaling h₁ 0 (fun t z => by simp [scaling_entries hh]) z
    · simpa using eq_of_scaling h₂ 0 (fun t z => by simp [scaling_entries hh]) z
  have hroot : F₀ {root} = 0 := field_eq_zero hh {root} 0 (by simp)
  let p : space.Point := ((1 : ℂ), (1 : ℂ), fun _ => (0 : ℂ))
  have hswap : ∀ v : ℂ × ℂ, F₀ ∅ p (v.2, v.1) =
      ((F₀ ∅ p v).2, (F₀ ∅ p v).1) := fun v => by
    have h := underlying_hom f p v
    have e : ∀ w : ℂ × ℂ, koszulXY.diff ∅ p w = (w.2, w.1) := fun w => by
      show Forms.single (∅ : Finset (Root 2 1)) (swapField _ _) ∅ p w = _
      rw [Forms.single_apply_self]
      exact (swapField_apply _ _ _ _).trans (by simp [p])
    exact ((congrArg _ (e v)).symm.trans h).trans (e _)
  have heven : (F₀ ∅ p (1, 0)).2 = 0 := by
    have h := congrArg Prod.snd (hh.parity ∅ p (1, 0))
    simp [evenOdd] at h
    linear_combination (-1 / 2 : ℂ) * h
  refine ⟨(F₀ ∅ p (1, 0)).1, funext fun T => funext fun z =>
    LinearMap.ext fun (v : ℂ × ℂ) => ?_⟩
  show F₀ T z v = (((F₀ ∅ p (1, 0)).1 • space.idField (ℂ × ℂ)) T z) v
  rcases forms_cases T with rfl | rfl
  · simp only [Pi.smul_apply, BorelSpace.idField, Forms.single_apply_self]
    rw [hconst z, ← hconst p]
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    have h01 : F₀ ∅ p (0, 1) = ((F₀ ∅ p (1, 0)).2, (F₀ ∅ p (1, 0)).1) := hswap (1, 0)
    conv_lhs => rw [hv, map_add, map_smul, map_smul, h01]
    refine Prod.ext ?_ ?_
    · show v.1 * (F₀ ∅ p (1, 0)).1 + v.2 * (F₀ ∅ p (1, 0)).2 = (F₀ ∅ p (1, 0)).1 * v.1
      rw [heven]; ring
    · show v.1 * (F₀ ∅ p (1, 0)).2 + v.2 * (F₀ ∅ p (1, 0)).1 = (F₀ ∅ p (1, 0)).1 * v.2
      rw [heven]; ring
  · rw [hroot]
    simp only [Pi.smul_apply, BorelSpace.idField,
      Forms.single_apply_ne (Finset.singleton_ne_empty root)]
    simp

/-- In the homotopy category `(x, y)` is not zero: its identity is not the zero map. -/
theorem koszul_class_id_ne_zero :
    (Quotient.functor _).map (zeroHom koszulXY koszulXY) ≠
      𝟙 ((Quotient.functor _).obj koszulXY : LargeHomotopyCategory space _) := by
  intro h
  rw [← (Quotient.functor _).map_id, Quotient.functor_map_eq_iff] at h
  replace h := (koszul_homotopic_iff _ _).1 h
  let p₀ : space.Point := ((0 : ℂ), (0 : ℂ), (0 : Fin 2 → ℂ))
  let u₀ : koszulXY.carrier := ((1 : ℂ), (0 : ℂ))
  have h' : (0 : space.Field koszulXY.carrier koszulXY.carrier) ∅ p₀ u₀ =
      space.idField koszulXY.carrier ∅ p₀ u₀ :=
    congrArg (fun u : koszulXY ⟶ koszulXY => u.field ∅ p₀ u₀) h
  rw [BorelSpace.idField, Forms.single_apply_self] at h'
  exact zero_ne_one (congrArg Prod.fst (show ((0 : ℂ), (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) from h'))

theorem koszulXY_not_isContractible : ¬koszulXY.IsContractible := fun h =>
  koszul_class_id_ne_zero (h.elim _ _)

/-- The endomorphisms of `(x, y)` in the homotopy category are the scalars, each once. -/
theorem koszul_class_endomorphisms :
    ∃ s : ℂ → (koszulXY ⟶ koszulXY), (∀ c, (s c).field = c • space.idField koszulXY.carrier) ∧
      Function.Bijective fun c => ((Quotient.functor _).map (s c) :
        ((Quotient.functor _).obj koszulXY : LargeHomotopyCategory space _) ⟶
          (Quotient.functor _).obj koszulXY) := by
  have hd : ∀ T, T ≠ ∅ → koszulXY.diff T = 0 := fun _ hT => Forms.single_apply_ne hT _
  have hs (c : ℂ) : ∃ f : koszulXY ⟶ koszulXY, f.field = c • space.idField koszulXY.carrier :=
    ⟨EquivariantFactorization.strictHom hd hd (fun _ => c • LinearMap.id)
      (fun w => const_mem_regularMaps (c • w)) (by simp) (by simp) (by simp), by
      funext T
      rcases eq_or_ne T ∅ with rfl | h
      · simp [EquivariantFactorization.strictHom, BorelSpace.idField, Forms.single]
        rfl
      · simp [EquivariantFactorization.strictHom, BorelSpace.idField, Forms.single, h]⟩
  choose s hs using hs
  refine ⟨s, hs, fun c c' h => ?_, fun φ => ?_⟩
  · have := (koszul_homotopic_iff _ _).1 ((Quotient.functor_map_eq_iff _ _ _).1 h)
    let p₀ : space.Point := ((0 : ℂ), (0 : ℂ), (0 : Fin 2 → ℂ))
    let u₀ : koszulXY.carrier := ((1 : ℂ), (0 : ℂ))
    have h' := congrArg (fun u : koszulXY ⟶ koszulXY => u.field ∅ p₀ u₀) this
    simp only [hs, Pi.smul_apply, BorelSpace.idField, Forms.single_apply_self] at h'
    have h'' : c * 1 = c' * 1 := congrArg Prod.fst h'
    simpa using h''
  · obtain ⟨f, rfl⟩ := (Quotient.functor _).map_surjective φ
    obtain ⟨c, hc⟩ := koszul_endomorphism f
    exact ⟨c, congrArg _ (EquivariantFactorization.Hom.ext ((hs c).trans hc.symm))⟩

/-- Multiplying the entries by `c` and `c⁻¹` does not change the factorization up to isomorphism:
only the ideal of the row and the potential matter. -/
theorem koszulObject_iso (c : ℂ) (hc : c ≠ 0) :
    Nonempty (((Quotient.functor _).obj (koszulObject c hc) :
      LargeHomotopyCategory space _) ≅ (Quotient.functor _).obj koszulXY) := by
  have hd : ∀ (a : ℂ) (ha : a ≠ 0) T, T ≠ ∅ → (koszulObject a ha).diff T = 0 :=
    fun _ _ _ hT => Forms.single_apply_ne hT _
  have hd₀ : ∀ (a : ℂ) (ha : a ≠ 0) (z : space.Point) (w : ℂ × ℂ),
      (koszulObject a ha).diff ∅ z w = ((a⁻¹ * z.2.1 * w.2, a * z.1 * w.1) : ℂ × ℂ) :=
    fun a ha z w => (congrArg (fun f : space.Point → ℂ × ℂ →ₗ[ℂ] ℂ × ℂ => f z w)
      (Forms.single_apply_self ∅ _)).trans (swapField_apply _ _ _ _)
  let L : ℂ → ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := fun a => LinearMap.prodMap (a • LinearMap.id) LinearMap.id
  let f (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : koszulObject a ha ⟶ koszulObject b hb :=
    EquivariantFactorization.strictHom (hd a ha) (hd b hb) (fun _ => L (a / b))
      (fun w => const_mem_regularMaps (L (a / b) w)) (fun z (w : ℂ × ℂ) => by
        show evenOdd (L (a / b) w) = L (a / b) (evenOdd w)
        simp [L, evenOdd]) (fun g z (w : ℂ × ℂ) => by
        show L (a / b) (charRep _ _ g w) = charRep _ _ g (L (a / b) w)
        simp [L, charRep_apply]
        ring) (fun z (w : ℂ × ℂ) => by
        refine (congrArg (L (a / b)) (hd₀ a ha z w)).trans
          ((hd₀ b hb z (L (a / b) w)).trans ?_).symm
        exact Prod.ext (by simp [L]; field_simp) (by simp [L]; field_simp))
  have inv : ∀ a b (ha : a ≠ 0) (hb : b ≠ 0), f a b ha hb ≫ f b a hb ha = 𝟙 _ := fun a b ha hb => by
    refine EquivariantFactorization.Hom.ext ((Forms.mul_single_empty _ _ _ _).trans
      (funext fun T => funext fun z => LinearMap.ext fun (v : ℂ × ℂ) => ?_))
    show Forms.single ∅ (fun _ => L (b / a)) T z (L (a / b) v) = space.idField (ℂ × ℂ) T z v
    rw [BorelSpace.idField]
    rcases eq_or_ne T ∅ with rfl | hT
    · rw [Forms.single_apply_self, Forms.single_apply_self]
      exact Prod.ext (by simp [L]; field_simp) rfl
    · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
      rfl
  exact ⟨(Quotient.functor _).mapIso ⟨f c 1 hc one_ne_zero, f 1 c one_ne_zero hc, inv _ _ _ _,
    inv _ _ _ _⟩⟩

end Koszul

section Unmixed

open FurtherNotions.EquivariantSplit

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded split : Bool} {W W' : Type} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

/-- The forms of a field in the roots of the copy `k` alone, the empty form left out: the
correction `∂_k`. -/
def copyPart (d : S.Field W W') (k : Fin ℓ) : S.Field W W' := fun T z =>
  if T ≠ ∅ ∧ ∀ a ∈ T, a.copy = k then d T z else 0

/-- No form of the field involves roots of two copies. -/
def IsUnmixed (d : S.Field W W') : Prop :=
  ∀ T, (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) → d T = 0

theorem sum_copyPart_apply (d : S.Field W W') {T : Finset (Root n ℓ)} (z : S.Point)
    (hT : T ≠ ∅) (h : ∀ a ∈ T, ∀ b ∈ T, a.copy = b.copy) :
    (∑ k, copyPart d k) T z = d T z := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hT
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a.copy]
  · exact if_pos ⟨hT, fun b hb => h b hb a ha⟩
  · intro k _ hk
    exact if_neg fun e => hk (e.2 a ha).symm
  · simp

theorem copyPart_sum_mixed (d : S.Field W W') {T : Finset (Root n ℓ)} (z : S.Point)
    (h : ∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) : (∑ k, copyPart d k) T z = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ => if_neg fun e => hab ((e.2 a ha).trans (e.2 b hb).symm)

/-- No form of a field is mixed exactly if its forms of positive degree are the sum `∂` over the
copies of corrections `∂_k` in the forms of one copy, so that the total is `d_ce + D + ∑ ∂_k`. -/
theorem isUnmixed_iff_sum (d : S.Field W W') :
    IsUnmixed d ↔ d = Forms.single ∅ (d ∅) + ∑ k, copyPart d k := by
  constructor
  · intro hX
    funext T z
    rw [Pi.add_apply, Pi.add_apply]
    rcases eq_or_ne T ∅ with rfl | hT
    · rw [Forms.single_apply_self, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_zero fun k _ => show copyPart d k ∅ z = 0 from if_neg fun e => e.1 rfl,
        add_zero]
    · rw [Forms.single_apply_ne hT, Pi.zero_apply, zero_add]
      by_cases h : ∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy
      · rw [copyPart_sum_mixed _ z h, hX T h, Pi.zero_apply]
      · push Not at h
        rw [sum_copyPart_apply _ z hT h]
  · intro e T h
    funext z
    have hT : T ≠ ∅ := by rintro rfl; simp at h
    rw [e, Pi.add_apply, Pi.add_apply, Forms.single_apply_ne hT, copyPart_sum_mixed _ z h]
    simp

/-- The split factorizations are the factorizations without mixed forms. -/
theorem isUnmixed_iff_split (X : MixedFactorization S F graded) :
    IsUnmixed X.diff ↔ ∃! Y, (unsplit S F graded).obj Y = X := by
  refine ⟨fun h => ⟨{ X with diff_of_copy_ne := fun _ => h }, rfl, ?_⟩, ?_⟩
  · rintro Y rfl
    rfl
  · rintro ⟨Y, rfl, -⟩
    exact Y.diff_of_copy_ne rfl

/-- A split factorization has exactly one correction `∂_k` for each copy, a form in the roots of
this copy alone, such that its total is `d_ce + D + ∑ ∂_k`. -/
theorem existsUnique_correction (X : EquivariantFactorization S F graded) :
    ∃! δ : Fin ℓ → S.Field X.carrier X.carrier,
      (∀ k T, δ k T ≠ 0 → T ≠ ∅ ∧ ∀ a ∈ T, a.copy = k) ∧
        X.diff = Forms.single ∅ (X.diff ∅) + ∑ k, δ k := by
  refine ⟨copyPart X.diff, ⟨fun k T h => ?_, (isUnmixed_iff_sum _).1 (X.diff_of_copy_ne rfl)⟩,
    fun δ ⟨hδ, e⟩ => funext fun k => funext fun T => ?_⟩
  · exact by_contra fun h' => h (funext fun z => if_neg h')
  · by_cases h : T ≠ ∅ ∧ ∀ a ∈ T, a.copy = k
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h.1
      have h' := congrFun e T
      rw [Pi.add_apply, Forms.single_apply_ne h.1, zero_add, Finset.sum_apply,
        Finset.sum_eq_single k (fun j _ hj => by_contra fun h' =>
          hj (((hδ j T h').2 a ha).symm.trans (h.2 a ha))) (by simp)] at h'
      exact h'.symm.trans (funext fun z => (if_pos h).symm)
    · rw [show copyPart X.diff k T = 0 from funext fun z => if_neg h]
      exact by_contra fun h' => h (hδ k T h')

/-- The correction of one copy passes the forms of the others with the sign of their degree. -/
theorem copyPart_scalarMul (X : EquivariantFactorization S F graded split) (k : Fin ℓ)
    (α : Finset (Root n ℓ) → S.Point → ℂ) (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    S.act X.sign X.sign (copyPart X.diff k) (Forms.scalarMul α m) =
      Forms.scalarMul (Forms.totalSign LinearMap.id α)
        (S.act X.sign X.sign (copyPart X.diff k) m) := by
  rw [BorelSpace.act_scalarMul X.sign_sign (p := 1) fun T z w => ?_, Forms.parityTwist_one]
  unfold copyPart
  split_ifs
  · exact X.isTorusHomogeneous.2.1 T z w
  · simp

end Unmixed

section Operators

open FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- An operator on cochains that is linear over functions and supercommutes with the generators,
as `U(𝔫^ℓ)`-linearity of `D_tot` asks of its part of degree zero, is the action of one field: a
form valued in linear maps. -/
theorem operator_is_field {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} (hσ : ∀ w, σ (σ w) = w)
    (hσ' : ∀ w, σ' (σ' w) = w) (p : ℤ) (Φ : S.cochains W →ₗ[ℂ] S.cochains W')
    (hfun : ∀ g m, Φ (mulC g m) = mulC g (Φ m))
    (hext : ∀ a m, Φ (extC a m) = (-1 : ℂ) ^ p • extC a (Φ m))
    (hsign : ∀ m, Φ (signC σ m) = (-1 : ℂ) ^ p • signC σ' (Φ m)) :
    ∃ f : S.Field W W', (∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') ∧
      (∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) ∧
      ∀ m, S.act σ σ' f m.1 = (Φ m).1 := by
  have h : IsFormMap ⊥ p (1 : Representation ℂ (EquivGroup G n ℓ) W) σ
      (1 : Representation ℂ (EquivGroup G n ℓ) W') σ' Φ := ⟨⟨hext, hfun⟩, hsign, fun s hs m => by
    obtain rfl := Subgroup.mem_bot.1 hs
    have e (V : Type) [AddCommGroup V] [Module ℂ V] (m : S.cochains V) :
        weightC (1 : Representation ℂ (EquivGroup G n ℓ) V) 1 m = m :=
      Subtype.ext (funext fun T => funext fun z => by simp)
    rw [e, e]
    simp⟩
  obtain ⟨f, hf, hact⟩ := h.exists_field (R₀ := R₀)
    ⟨fun w => const_mem_regularMaps w, hσ, fun _ _ => rfl⟩
    ⟨fun w => const_mem_regularMaps w, hσ', fun _ _ => rfl⟩
  exact ⟨f, hf.regular, hf.parity, hact⟩

end Operators

section TwoCopies

/-- The group with two copies of the Borel subgroup of `GL 2`. -/
abbrev H₂ : Type := EquivGroup Unit 2 2

/-- The trivial action on a point. -/
abbrev fixedAction : MulAction H₂ Unit where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A point, with two copies of the Borel subgroup. -/
abbrev twoCopies : BorelSpace Unit R 2 2 where
  Point := Unit
  action := fixedAction
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ ha := snd_mem_prodRing ha

/-- The root of the copy `k`. -/
def copyRoot (k : Fin 2) : Root 2 2 := ⟨k, 0, 1, by decide⟩

theorem copyRoot_eq (a : Root 2 2) : a = copyRoot a.copy := by
  have hr : a.row = 0 ∧ a.col = 1 := by
    have := a.row_lt_col
    revert this
    generalize a.row = i
    generalize a.col = j
    fin_cases i <;> fin_cases j <;> simp
  exact Root.ext rfl hr.1 hr.2

/-- The diagonal entry `i` of the copy `k`, as a character. -/
def copyEntry (k : Fin 2) (i : Fin 2) : H₂ →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun h => ((h.2.1 k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i
      map_one' := by simp
      map_mul' := fun g h => borel_entry_mul (g.2.1 k) (h.2.1 k) i }

theorem copyEntry_apply (k i : Fin 2) (h : H₂) :
    (copyEntry k i h : ℂ) = ((h.2.1 k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i :=
  rfl

/-- The quotient of the diagonal entries of the copy `k`: the root. -/
def rootChar (k : Fin 2) : H₂ →* ℂˣ := copyEntry k 0 * (copyEntry k 1)⁻¹

/-- The character `μ`. -/
def muChar₂ : H₂ →* ℂˣ where
  toFun h := h.2.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rootChar_rootSubgroup (k : Fin 2) (a : Root 2 2) (t : ℂ) :
    rootChar k (rootSubgroup (G := Unit) a t) = 1 := by
  rw [copyRoot_eq a]
  refine Units.ext ?_
  by_cases h : k = a.copy <;>
    simp [rootChar, copyEntry_apply, rootSubgroup, copyRoot, h, Matrix.transvection]

theorem rootChar_regular (k : Fin 2) :
    (fun h => (rootChar k h : ℂ)) ∈ equivGroupRing R 2 2 := by
  have h₀ : (fun h : H₂ => ((h.2.1 k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∈
      equivGroupRing R 2 2 :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, 0, 0), rfl⟩)))
  have h₁ : (fun h : H₂ => (((h.2.1 k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1)⁻¹) ∈
      equivGroupRing R 2 2 :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, 1), rfl⟩))
  convert Subalgebra.mul_mem _ h₀ h₁ using 1
  funext h
  simp [rootChar, copyEntry_apply]

/-- The diagonal representation of characters. -/
def diagRep {N : ℕ} (χ : Fin N → H₂ →* ℂˣ) : Representation ℂ H₂ (Fin N → ℂ) where
  toFun h :=
    { toFun := fun v i => (χ i h : ℂ) * v i
      map_add' := fun v w => funext fun i => mul_add _ _ _
      map_smul' := fun c v => funext fun i => mul_left_comm _ c _ }
  map_one' := by ext; simp
  map_mul' g h := LinearMap.ext fun v => funext fun i => by simp [mul_assoc]

theorem diagRep_apply {N : ℕ} (χ : Fin N → H₂ →* ℂˣ) (h : H₂) (v : Fin N → ℂ) (i : Fin N) :
    diagRep χ h v i = (χ i h : ℂ) * v i :=
  rfl

theorem twoCopies_ce {N : ℕ} {χ : Fin N → H₂ →* ℂˣ}
    (hu : ∀ i a t, χ i (rootSubgroup (G := Unit) a t) = 1)
    (m : Finset (Root 2 2) → twoCopies.Point → Fin N → ℂ) : twoCopies.ce (diagRep χ) m = 0 := by
  have hl : ∀ a f, twoCopies.lie (diagRep χ) a f = 0 := fun a f => by
    rw [BorelSpace.lie, show (fun t => twoCopies.mapRep (diagRep χ) (rootSubgroup a t) f) =
      fun _ => f from funext fun t => funext fun z => funext fun i => by
        show (χ i (rootSubgroup (G := Unit) a t) : ℂ) * f z i = f z i
        rw [hu]; simp]
    exact curveDeriv_const _
  have hb : ∀ a, twoCopies.bracketForm a m = 0 := fun a => by
    have : IsEmpty {j : Fin 2 // a.row < j ∧ j < a.col} := by
      rw [copyRoot_eq a]
      exact ⟨fun j => by
        have h₁ : (0 : ℕ) < (j.1 : ℕ) := j.2.1
        have h₂ : (j.1 : ℕ) < 1 := j.2.2
        omega⟩
    exact Finset.sum_eq_zero fun j _ => isEmptyElim j
  simp only [BorelSpace.ce, BorelSpace.ceOn]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hb]
  funext T z
  simp [Forms.ext_apply, BorelSpace.lieForm, hl]

/-- The field of forms `u` from the last coordinate. -/
def cornerField {N : ℕ} (u : Finset (Root 2 2) → Fin (N + 1) → ℂ) :
    twoCopies.Field (Fin (N + 1) → ℂ) (Fin (N + 1) → ℂ) :=
  fun T _ => (LinearMap.proj (Fin.last N)).smulRight (u T)

theorem cornerField_apply {N : ℕ} (u : Finset (Root 2 2) → Fin (N + 1) → ℂ)
    (T : Finset (Root 2 2)) (z : twoCopies.Point) (v : Fin (N + 1) → ℂ) :
    cornerField u T z v = v (Fin.last N) • u T :=
  rfl

theorem isHomogeneous_cornerField {N : ℕ} {χ : Fin (N + 1) → H₂ →* ℂˣ} {ε : Fin (N + 1) → ℂ}
    {u : Finset (Root 2 2) → Fin (N + 1) → ℂ}
    (hpar : ∀ T i, ε i * u T i = (-1 : ℂ) ^ (1 + T.card) * ε (Fin.last N) * u T i)
    (hwt : ∀ (s : StrongGroup Unit 2 2) T i, (χ (Fin.last N) (strongIncl Unit 2 2 s) : ℂ) * u T i =
      (monomialWeight Unit T s : ℂ) * (s.2.2.2 : ℂ) * (χ i (strongIncl Unit 2 2 s) : ℂ) * u T i) :
    twoCopies.IsHomogeneous (diagRep χ) (LinearMap.mulLeft ℂ ε) (diagRep χ) (LinearMap.mulLeft ℂ ε)
      1 (cornerField u) where
  regular _ _ := const_mem_regularMaps _
  parity T z v := funext fun i => by
    show ε i * (v (Fin.last N) * u T i) =
      (-1 : ℂ) ^ ((1 : ℤ) + T.card) * ((ε (Fin.last N) * v (Fin.last N)) * u T i)
    rw [show (1 : ℤ) + T.card = ((1 + T.card : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    linear_combination v (Fin.last N) * hpar T i
  equivariant s T z v := funext fun i => by
    show (χ (Fin.last N) (strongIncl Unit 2 2 s) : ℂ) * v (Fin.last N) * u T i =
      ((monomialWeight Unit T s : ℂ) * (s.2.2.2 : ℂ) ^ (1 : ℤ)) *
        ((χ i (strongIncl Unit 2 2 s) : ℂ) * (v (Fin.last N) * u T i))
    rw [zpow_one]
    linear_combination v (Fin.last N) * hwt s T i

theorem isRationalRep_diagRep {N : ℕ} {χ : Fin N → H₂ →* ℂˣ}
    (hχ : ∀ i, (fun h => (χ i h : ℂ)) ∈ equivGroupRing R 2 2) : IsRationalRep R (diagRep χ) :=
  fun v => by
    have := Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
      smul_vec_mem_regularMaps (hχ i) (Pi.single i (v i) : Fin N → ℂ)
    convert this using 1
    funext h i
    simp [diagRep_apply, Finset.sum_apply, Pi.single_apply]

theorem mulLeft_mulLeft {N : ℕ} {ε : Fin N → ℂ} (hε : ∀ i, ε i * ε i = 1) (v : Fin N → ℂ) :
    LinearMap.mulLeft ℂ ε (LinearMap.mulLeft ℂ ε v) = v :=
  funext fun i => by simp [← mul_assoc, hε]

theorem totalOp_cornerField {N : ℕ} {χ : Fin (N + 1) → H₂ →* ℂˣ} {ε : Fin (N + 1) → ℂ}
    {u : Finset (Root 2 2) → Fin (N + 1) → ℂ}
    (hu : ∀ i a t, χ i (rootSubgroup (G := Unit) a t) = 1) (hε : ∀ i, ε i * ε i = 1)
    (hlast : ∀ T, u T (Fin.last N) = 0)
    (hh : twoCopies.IsHomogeneous (diagRep χ) (LinearMap.mulLeft ℂ ε) (diagRep χ)
      (LinearMap.mulLeft ℂ ε) 1 (cornerField u))
    (m : Finset (Root 2 2) → twoCopies.Point → Fin (N + 1) → ℂ) :
    twoCopies.totalOp (diagRep χ) (LinearMap.mulLeft ℂ ε) (cornerField u)
      (twoCopies.totalOp (diagRep χ) (LinearMap.mulLeft ℂ ε) (cornerField u) m) = 0 := by
  have hsq : twoCopies.compField (LinearMap.mulLeft ℂ ε) (LinearMap.mulLeft ℂ ε) (cornerField u)
      (cornerField u) = 0 := by
    funext T z
    refine LinearMap.ext fun v => ?_
    rw [BorelSpace.compField_apply]
    refine Finset.sum_eq_zero fun U _ => ?_
    rw [hh.conjParity_pow (mulLeft_mulLeft hε), LinearMap.smul_apply, cornerField_apply,
      cornerField_apply, Pi.smul_apply, hlast]
    simp
  simp only [BorelSpace.totalOp, twoCopies_ce hu, zero_add]
  rw [← BorelSpace.act_compField (mulLeft_mulLeft hε), hsq]
  funext T z
  simp [BorelSpace.act]

/-- The factorization of `0` with no differential and with the given forms as corrections. -/
def cornerObject {split : Bool} {N : ℕ} (χ : Fin (N + 1) → H₂ →* ℂˣ) (ε : Fin (N + 1) → ℂ)
    (u : Finset (Root 2 2) → Fin (N + 1) → ℂ)
    (hχ : ∀ i, (fun h => (χ i h : ℂ)) ∈ equivGroupRing R 2 2)
    (hu : ∀ i a t, χ i (rootSubgroup (G := Unit) a t) = 1) (hε : ∀ i, ε i * ε i = 1)
    (hlast : ∀ T, u T (Fin.last N) = 0)
    (hpar : ∀ T i, ε i * u T i = (-1 : ℂ) ^ (1 + T.card) * ε (Fin.last N) * u T i)
    (hwt : ∀ (s : StrongGroup Unit 2 2) T i, (χ (Fin.last N) (strongIncl Unit 2 2 s) : ℂ) * u T i =
      (monomialWeight Unit T s : ℂ) * (s.2.2.2 : ℂ) * (χ i (strongIncl Unit 2 2 s) : ℂ) * u T i)
    (hcopy : split = true → ∀ T, (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ b.copy) → u T = 0) :
    EquivariantFactorization twoCopies 0 true split where
  carrier := Fin (N + 1) → ℂ
  rep := diagRep χ
  rational := isRationalRep_diagRep hχ
  sign := LinearMap.mulLeft ℂ ε
  sign_sign := mulLeft_mulLeft hε
  sign_rep h v := funext fun i => mul_left_comm _ _ _
  diff := cornerField u
  homogeneous := isHomogeneous_cornerField hpar hwt
  filtered := exists_filtration (LinearMap.ker (LinearMap.proj (Fin.last N)))
    (by simp +contextual [diagRep_apply]) (by simp +contextual)
    (by simp [cornerField_apply, hlast]) (by simp +contextual [cornerField_apply])
  total_total m _ := by
    rw [totalOp_cornerField hu hε hlast (isHomogeneous_cornerField hpar hwt)]
    funext T z
    simp [BorelSpace.potentialMul]
  diff_of_copy_ne h T hT := funext fun z => LinearMap.ext fun v => by
    simp [cornerField_apply, hcopy h T hT]

/-- The corrections `∂_l` and `∂_r` of two copies, with no mixed form. -/
def splitObject : EquivariantFactorization twoCopies 0 :=
  cornerObject (N := 2) ![rootChar 0, rootChar 1, 1] ![1, 1, 1]
    (fun T => if T = {copyRoot 0} then ![1, 0, 0] else if T = {copyRoot 1} then ![0, 1, 0] else 0)
    (fun i => by
      fin_cases i
      · exact rootChar_regular 0
      · exact rootChar_regular 1
      · exact (equivGroupRing R 2 2).one_mem)
    (fun i a t => by fin_cases i <;> simp [rootChar_rootSubgroup])
    (fun i => by fin_cases i <;> simp)
    (fun T => by split_ifs <;> simp [Fin.last])
    (fun T i => by
      split_ifs with h h'
      · subst h; fin_cases i <;> simp [Fin.last]
      · subst h'; fin_cases i <;> simp [Fin.last]
      · simp)
    (fun s T i => by
      split_ifs with h h'
      · subst h; fin_cases i <;> simp [Fin.last, monomialWeight, rootWeight, rootChar, copyRoot,
          copyEntry_apply, strongIncl]
        field_simp
      · subst h'; fin_cases i <;> simp [Fin.last, monomialWeight, rootWeight, rootChar, copyRoot,
          copyEntry_apply, strongIncl]
        field_simp
      · simp)
    (fun _ T ⟨a, ha, b, hb, hab⟩ => by
      split_ifs with h h'
      · subst h; simp_all
      · subst h'; simp_all
      · rfl)

/-- A factorization with a form in the roots of both copies. -/
def mixedObject : MixedFactorization twoCopies 0 :=
  cornerObject (N := 1) ![rootChar 0 * rootChar 1 * muChar₂, 1] ![1, -1]
    (fun T => if T = {copyRoot 0, copyRoot 1} then ![1, 0] else 0)
    (fun i => by
      fin_cases i
      · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (rootChar_regular 0) (rootChar_regular 1))
          (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert _ _)))))
      · exact (equivGroupRing R 2 2).one_mem)
    (fun i a t => by
      fin_cases i <;>
        simp [rootChar_rootSubgroup, show muChar₂ (rootSubgroup (G := Unit) a t) = 1 from rfl])
    (fun i => by fin_cases i <;> simp)
    (fun T => by split_ifs <;> simp [Fin.last])
    (fun T i => by
      split_ifs with h
      · subst h; fin_cases i <;> simp [Fin.last, copyRoot, Root.ext_iff]
        norm_num
      · simp)
    (fun s T i => by
      split_ifs with h
      · subst h; fin_cases i <;> simp [Fin.last, monomialWeight, rootWeight, rootChar, muChar₂,
          copyRoot, copyEntry_apply, strongIncl, Root.ext_iff]
        field_simp
      · simp)
    nofun

/-- On two copies there are factorizations with a correction in each copy. -/
theorem copyPart_splitObject_ne (k : Fin 2) : copyPart splitObject.diff k ≠ 0 := by
  intro h
  have := congrFun (congrFun h {copyRoot k}) ()
  replace this : splitObject.diff {copyRoot k} () = 0 :=
    (if_pos ⟨Finset.singleton_ne_empty _, by simp [copyRoot]⟩).symm.trans this
  have h' := congrFun (LinearMap.congr_fun this ![0, 0, 1]) (Fin.castSucc k)
  have h'' : (![0, 0, 1] : Fin 3 → ℂ) 2 * (if ({copyRoot k} : Finset (Root 2 2)) = {copyRoot 0}
      then ![(1 : ℂ), 0, 0]
      else if ({copyRoot k} : Finset (Root 2 2)) = {copyRoot 1} then ![0, 1, 0]
      else 0) (Fin.castSucc k) = 0 := h'
  fin_cases k <;> simp [copyRoot, Root.ext_iff] at h''

/-- A form may involve the roots of both copies: then the corrections are not a sum over copies. -/
theorem mixed_not_isUnmixed :
    ¬IsUnmixed mixedObject.diff ∧ mixedObject.diff ≠
      Forms.single ∅ (mixedObject.diff ∅) + ∑ k, copyPart mixedObject.diff k := by
  have h : ¬IsUnmixed mixedObject.diff := fun h => by
    have := congrFun (h {copyRoot 0, copyRoot 1}
      ⟨copyRoot 0, by simp, copyRoot 1, by simp, by simp [copyRoot]⟩) ()
    have h' := congrFun (LinearMap.congr_fun this ![0, 1]) (0 : Fin 2)
    have h'' : (![0, 1] : Fin 2 → ℂ) 1 * (if ({copyRoot 0, copyRoot 1} : Finset (Root 2 2)) =
        {copyRoot 0, copyRoot 1} then ![(1 : ℂ), 0] else 0) 0 = 0 := h'
    simp at h''
  exact ⟨h, fun e => h ((isUnmixed_iff_sum _).2 e)⟩

/-- A form in the roots of both copies is no correction, except of a mixed factorization. -/
theorem mixed_is_not_object :
    ¬∃ (X : EquivariantFactorization twoCopies 0) (e : X.carrier ≃ₗ[ℂ] (Fin 2 → ℂ)),
      ∀ z, e (X.diff {copyRoot 0, copyRoot 1} z (e.symm ![0, 1])) = ![1, 0] := by
  rintro ⟨X, e, he⟩
  have h := he ()
  rw [X.diff_of_copy_ne rfl _ ⟨copyRoot 0, by simp, copyRoot 1, by simp, by simp [copyRoot]⟩] at h
  simpa using congrFun h 0

/-- The torus of each copy acts strongly: without the weights of the roots the corrections of two
copies give no object. -/
theorem untwisted_is_not_object :
    ¬∃ (X : EquivariantFactorization twoCopies 0) (e : X.carrier ≃ₗ[ℂ] (Fin 3 → ℂ)),
      (∀ h w, e (X.rep h w) = e w) ∧
        ∀ z, e (X.diff {copyRoot 1} z (e.symm ![0, 0, 1])) = ![0, 1, 0] := by
  rintro ⟨X, e, hρ, hd⟩
  let c : Fin 2 → Fin 2 → ℂˣ := ![1, ![Units.mk0 2 two_ne_zero, 1]]
  let s : StrongGroup Unit 2 2 := (1, c, 1)
  have h := congrArg e (X.homogeneous.equivariant s {copyRoot 1} () (e.symm ![0, 0, 1]))
  rw [show X.rep (strongIncl Unit 2 2 s) (e.symm ![0, 0, 1]) = e.symm ![0, 0, 1] from
    e.injective (hρ _ _), map_smul, hρ] at h
  have h' := congrFun h 1
  erw [hd] at h'
  simp [monomialWeight, rootWeight, copyRoot, s, c] at h'

/-- In the homotopy category these objects are not zero. -/
theorem split_not_isContractible : ¬splitObject.IsContractible := by
  intro hc
  let zero : splitObject ⟶ splitObject :=
    ⟨0, BorelSpace.isHomogeneous_zero _, fun m _ => by simp⟩
  have h := hc.elim ((Quotient.functor _).map zero) (𝟙 _)
  rw [← (Quotient.functor _).map_id, Quotient.functor_map_eq_iff] at h
  obtain ⟨f, -, e⟩ := EquivariantFactorization.homotopic_symm h
  let v : splitObject.carrier := (![0, 0, 1] : Fin 3 → ℂ)
  have e' := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) ()
  have ht : ∀ m, splitObject.total m ∅ () = 0 := fun m => by
    show twoCopies.ce splitObject.rep m ∅ () + twoCopies.act _ _ splitObject.diff m ∅ () = 0
    have hz : splitObject.diff ∅ () = 0 := LinearMap.ext fun w => by
      show (show Fin 3 → ℂ from w) 2 • (if (∅ : Finset (Root 2 2)) = {copyRoot 0}
        then ![(1 : ℂ), 0, 0] else if (∅ : Finset (Root 2 2)) = {copyRoot 1} then ![0, 1, 0]
        else 0) = 0
      rw [if_neg (Finset.singleton_ne_empty _).symm, if_neg (Finset.singleton_ne_empty _).symm,
        smul_zero]
    rw [ce_empty, act_at_empty, zero_add, hz]
    simp
  rw [EquivariantFactorization.id_field, show zero.field = 0 from rfl, sub_zero,
    BorelSpace.act_idField splitObject.sign_sign, Pi.add_apply, Pi.add_apply, ht, act_at_empty,
    ht, map_zero, add_zero, Forms.single_apply_self] at e'
  exact one_ne_zero (congrFun (show (![0, 0, 1] : Fin 3 → ℂ) = 0 from e') 2)

/-- The factorization of `0` of rank one, without a differential, of a weight and a parity. -/
def oneDim (χ : H₂ →* ℂˣ) (ε : ℂ) (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R 2 2)
    (hu : ∀ a t, χ (rootSubgroup (G := Unit) a t) = 1) (hε : ε * ε = 1) :
    EquivariantFactorization twoCopies 0 :=
  cornerObject (N := 0) (fun _ => χ) (fun _ => ε) 0 (fun _ => hχ) (fun _ => hu) (fun _ => hε)
    (fun _ => rfl) (fun _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => rfl

theorem total_oneDim {χ : H₂ →* ℂˣ} {ε : ℂ} (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R 2 2)
    (hu : ∀ a t, χ (rootSubgroup (G := Unit) a t) = 1) (hε : ε * ε = 1)
    (m : Finset (Root 2 2) → twoCopies.Point → (oneDim χ ε hχ hu hε).carrier) :
    (oneDim χ ε hχ hu hε).total m = 0 := by
  have hd : (oneDim χ ε hχ hu hε).diff = 0 := funext fun T => funext fun z =>
    LinearMap.ext fun v => smul_zero _
  show twoCopies.ce (oneDim χ ε hχ hu hε).rep m +
    twoCopies.act _ _ (oneDim χ ε hχ hu hε).diff m = 0
  rw [hd, BorelSpace.zero_act, add_zero]
  exact twoCopies_ce (fun _ => hu) m

/-- The form of the root of the first copy with the value `1`. -/
def rootForm : twoCopies.Field (Fin 1 → ℂ) (Fin 1 → ℂ) :=
  Forms.single {copyRoot 0} fun _ => LinearMap.id

theorem isHomogeneous_rootForm {σ σ' : (Fin 1 → ℂ) →ₗ[ℂ] Fin 1 → ℂ} (hσ : ∀ v, σ v = v)
    (hσ' : ∀ v, σ' v = -v) :
    twoCopies.IsHomogeneous (diagRep fun _ => 1) σ (diagRep fun _ => rootChar 0 * muChar₂) σ' 0
      rootForm where
  regular T v := const_mem_regularMaps (rootForm T () v)
  parity T z v := by
    rcases eq_or_ne T {copyRoot 0} with rfl | hT
    · simp [rootForm, Forms.single_apply_self, hσ, hσ']
    · simp [rootForm, Forms.single_apply_ne hT]
  equivariant s T z v := by
    rcases eq_or_ne T {copyRoot 0} with rfl | hT
    · funext i
      simp [rootForm, Forms.single_apply_self, diagRep_apply, monomialWeight, rootWeight, rootChar,
        muChar₂, copyRoot, copyEntry_apply, strongIncl]
      field_simp
    · simp [rootForm, Forms.single_apply_ne hT]

/-- Two maps with the same part without forms may have different classes. -/
theorem exists_class_ne :
    ∃ (S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 2) (X Y : EquivariantFactorization S 0)
      (f g : X ⟶ Y), f.field ∅ = g.field ∅ ∧
        ((Quotient.functor _).map f : ((Quotient.functor _).obj X :
          LargeHomotopyCategory S 0) ⟶ (Quotient.functor _).obj Y) ≠
            (Quotient.functor _).map g := by
  have hμ : (fun h => ((rootChar 0 * muChar₂) h : ℂ)) ∈ equivGroupRing R 2 2 :=
    Subalgebra.mul_mem _ (rootChar_regular 0) (Algebra.subset_adjoin (Or.inr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  have hu : ∀ a t, (rootChar 0 * muChar₂) (rootSubgroup (G := Unit) a t) = 1 := fun a t => by
    simp [rootChar_rootSubgroup, show muChar₂ (rootSubgroup (G := Unit) a t) = 1 from rfl]
  let X := oneDim 1 1 (equivGroupRing R 2 2).one_mem (fun _ _ => rfl) (one_mul 1)
  let Y := oneDim (rootChar 0 * muChar₂) (-1) hμ hu (by norm_num)
  let f : X ⟶ Y := ⟨rootForm, isHomogeneous_rootForm (fun v => funext fun i => one_mul _)
    (fun v => funext fun i => neg_one_mul _), fun m _ => by
      rw [total_oneDim, total_oneDim]; exact BorelSpace.act_zero _⟩
  let g : X ⟶ Y := ⟨0, BorelSpace.isHomogeneous_zero _, fun m _ => by simp⟩
  have h0 : rootForm ∅ = 0 := Forms.single_apply_ne (Finset.singleton_ne_empty _).symm _
  refine ⟨twoCopies, X, Y, f, g, h0, fun h => ?_⟩
  obtain ⟨k, -, e⟩ := (Quotient.functor_map_eq_iff _ _ _).1 h
  let v : X.carrier := fun _ => (1 : ℂ)
  have e' := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) {copyRoot 0}) ()
  rw [total_oneDim, total_oneDim, BorelSpace.act_zero, add_zero, BorelSpace.act_single_const,
    show f.field - g.field = rootForm from sub_zero _] at e'
  have h1 : rootForm {copyRoot 0} () (fun _ => 1) = fun _ => 1 := by
    simp [rootForm, Forms.single_apply_self]
  exact one_ne_zero (congrFun (h1.symm.trans e') 0)

end TwoCopies

section Potential

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded split : Bool} (X : EquivariantFactorization S F graded split)

/-- The part of the total of a value in the form of one root. -/
theorem total_single_root {f : S.Point → X.carrier} (a : Root n ℓ) (z : S.Point) :
    X.total (Forms.single ∅ f) {a} z = S.lie X.rep a f z + X.diff {a} z (f z) := by
  have hce : S.ce X.rep (Forms.single ∅ f) {a} z = S.lie X.rep a f z := by
    rw [BorelSpace.ce, BorelSpace.ceOn_single_empty, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single a]
    · simp [Forms.ext_apply, Forms.single_apply_self]
    · intro b _ hb
      rw [Forms.ext_apply, if_neg (by simpa using hb)]
    · simp
  show S.ce X.rep (Forms.single ∅ f) {a} z + S.act X.sign X.sign X.diff (Forms.single ∅ f) {a} z = _
  rw [hce, BorelSpace.act, Forms.mul_single_empty]
  rfl

theorem potentialMul_single (v : X.carrier) :
    S.potentialMul F (Forms.single ∅ fun _ => v) = Forms.single ∅ fun z => F z • v := by
  funext T z
  by_cases hT : T = ∅ <;> simp [BorelSpace.potentialMul, Forms.single, hT]

/-- The potential of a factorization that is not zero is regular. -/
theorem potential_mem_ring [Nontrivial X.carrier] : F ∈ S.ring := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X.carrier)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ X.carrier, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  have hm := BorelSpace.single_mem_cochains (S := S) ∅ (const_mem_regularMaps v)
  have h := X.total_mem_cochains (X.total_mem_cochains hm) ∅
  have e : X.total (X.total (Forms.single ∅ fun _ => v)) = Forms.single ∅ fun z => F z • v :=
    (X.total_total _ hm).trans (potentialMul_single X v)
  rw [e, Forms.single_apply_self] at h
  have h' := linearMap_comp_mem_regularMaps ((φ v)⁻¹ • φ) h
  rw [← regularMaps_complex]
  convert h' using 1
  funext z
  simp
  field_simp

/-- The potential of a factorization that is not zero is fixed by the unipotent radicals. -/
theorem potential_rootSubgroup [Nontrivial X.carrier] (a : Root n ℓ) (t : ℂ) (z : S.Point) :
    F (rootSubgroup (G := G) a t • z) = F z := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X.carrier)
  have hF := potential_mem_ring X
  have hm := BorelSpace.single_mem_cochains (S := S) ∅ (const_mem_regularMaps v)
  have hlie : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a F = 0 := by
    funext z
    have h₁ : X.total (Forms.single ∅ fun z => F z • v) {a} z =
        F z • X.total (Forms.single ∅ fun _ => v) {a} z := by
      rw [← potentialMul_single, ← X.total_total _ hm]
      exact congrFun (congrFun (X.total_total _ (X.total_mem_cochains hm)) {a}) z
    have h₂ := congrFun (BorelSpace.lie_bilinear (ρ'' := X.rep) isRationalRep_trivial X.rational
      (LinearMap.lsmul ℂ X.carrier) (fun h c w => by simp) a
      (regularMaps_complex.2 hF) (const_mem_regularMaps v)) z
    rw [total_single_root, total_single_root, map_smul, smul_add, add_left_inj] at h₁
    simp only [LinearMap.lsmul_apply, Pi.add_apply] at h₂
    exact (smul_eq_zero.1 (right_eq_add.1 (h₁.symm.trans h₂))).resolve_right hv
  have hder : ∀ s : ℂ, HasDerivAt (fun s => F (rootSubgroup (G := G) a s • z)) 0 s := fun s => by
    have h := hasDerivAt_curveDeriv (BorelSpace.curve_mem isRationalRep_trivial a
      (regularMaps_complex.2 hF)) (LinearMap.proj (rootSubgroup (G := G) a s • z))
    have h' : HasDerivAt (fun t => F (rootSubgroup (G := G) a (s - t) • z)) 0 0 := by
      convert h using 1
      · funext t
        simp [rootSubgroup_inv, smul_smul, ← rootSubgroup_add, neg_add_eq_sub]
      · exact (congrFun hlie _).symm
    have h'' := HasDerivAt.scomp_of_eq s h' ((hasDerivAt_id s).const_sub s) (sub_self s).symm
    simpa [Function.comp_def] using h''
  have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simpa [rootSubgroup_zero] using hc

end Potential

/-- The potential of a factorization that is not zero is fixed by the torus `T^ℓ`. -/
theorem potential_torus {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {graded split : Bool}
    (X : EquivariantFactorization S F graded split) [Nontrivial X.carrier] (c : Fin ℓ → Fin n → ℂˣ)
    (z : S.Point) : F (strongIncl G n ℓ (1, c, 1) • z) = F z := by
  obtain ⟨w, hw⟩ := exists_ne (0 : X.carrier)
  have hD : ∀ w, X.diff ∅ (strongIncl G n ℓ (1, c, 1) • z) (X.rep (strongIncl G n ℓ (1, c, 1)) w) =
      X.rep (strongIncl G n ℓ (1, c, 1)) (X.diff ∅ z w) := fun w => by
    simpa using X.isTorusHomogeneous.2.2 c ∅ z w
  have h := underlying_square X (strongIncl G n ℓ (1, c, 1) • z)
    (X.rep (strongIncl G n ℓ (1, c, 1)) w)
  rw [hD, hD, underlying_square, map_smul] at h
  have hw' : X.rep (strongIncl G n ℓ (1, c, 1)) w ≠ 0 := fun e => hw (by
    have := congrArg (X.rep (strongIncl G n ℓ (1, c, 1))⁻¹) e
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this)
  exact (smul_left_injective ℂ hw' h).symm

section Plain

open EquivariantFactorization FurtherNotions.EquivariantSplit

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {split : Bool}

/-- The potential of a graded factorization that is not zero has weight `t²`. -/
theorem potential_weight (X : EquivariantFactorization S F true split) [Nontrivial X.carrier]
    (s : StrongGroup G n ℓ) (z : S.Point) :
    F (strongIncl G n ℓ s • z) = (s.2.2.2 : ℂ) ^ 2 * F z := by
  obtain ⟨w, hw⟩ := exists_ne (0 : X.carrier)
  have hD : ∀ w, X.diff ∅ (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) w) =
      (s.2.2.2 : ℂ) • X.rep (strongIncl G n ℓ s) (X.diff ∅ z w) := fun w => by
    simpa using BorelSpace.IsHomogeneous.equivariant X.homogeneous s ∅ z w
  have h := underlying_square X (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) w)
  rw [hD, map_smul, hD, underlying_square, map_smul, smul_smul, smul_smul] at h
  have hw' : X.rep (strongIncl G n ℓ s) w ≠ 0 := fun e => hw (by
    have := congrArg (X.rep (strongIncl G n ℓ s)⁻¹) e
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this)
  linear_combination -(smul_left_injective ℂ hw' h)

/-- The projection of `G × B^ℓ × T_sc` to `B^ℓ`. -/
def borelPart : EquivGroup G n ℓ →* EquivGroup G n ℓ where
  toFun h := (1, h.2.1, 1)
  map_one' := rfl
  map_mul' _ _ := by simp

theorem isRationalRep_borelPart {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (ρ.comp borelPart : Representation ℂ (EquivGroup G n ℓ) W) := fun v =>
  comp_mem_regularMaps (f := fun h => ρ h v) borelPart (fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨b, hb, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
      · exact (equivGroupRing R₀ n ℓ).algebraMap_mem (b 1)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
      · have h1 : (fun _ => 1) ∈ equivGroupRing R₀ n ℓ := (equivGroupRing R₀ n ℓ).one_mem
        rcases hx with rfl | rfl | rfl | rfl <;> simpa [borelPart] using h1
    | algebraMap c => exact (equivGroupRing R₀ n ℓ).algebraMap_mem c
    | add x y _ _ hx hy => exact (equivGroupRing R₀ n ℓ).add_mem hx hy
    | mul x y _ _ hx hy => exact (equivGroupRing R₀ n ℓ).mul_mem hx hy) (hρ v)

/-- A graded factorization is a plain one when the actions of `G × T_sc` are forgotten. -/
def forget (X : EquivariantFactorization S F true split) :
    EquivariantFactorization S F false split where
  carrier := X.carrier
  rep := X.rep.comp borelPart
  rational := isRationalRep_borelPart X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep h := X.sign_rep (borelPart h)
  diff := X.diff
  homogeneous := ⟨X.isTorusHomogeneous, fun _ _ => X.rep.map_one⟩
  filtered := by
    obtain ⟨N, Φ, h₀, hN, h, hρ, hσ, hd⟩ := X.filtered
    exact ⟨N, Φ, h₀, hN, h, fun k g => hρ k (borelPart g), hσ, hd⟩
  total_total := X.total_total
  diff_of_copy_ne := X.diff_of_copy_ne

/-- The maps of graded factorizations are maps of plain ones. -/
def forgetMap {X Y : EquivariantFactorization S F true split} (f : X ⟶ Y) :
    forget X ⟶ forget Y where
  field := f.field
  homogeneous := (BorelSpace.IsHomogeneous.isTorusHomogeneous f.homogeneous :
    S.IsTorusHomogeneous X.rep X.sign Y.rep Y.sign 0 f.field)
  comm := f.comm

/-- The data `(M, D, ∂_1, …, ∂_ℓ)` of a plain split factorization: a representation of `B^ℓ` with a
parity, an odd operator `D`, and for each copy `k` of `B` a correction `∂_k` in the generators of
that copy, all equivariant for `T^ℓ`, such that the square of `d_ce + D + ∂_1 + ⋯ + ∂_ℓ` is `F`. -/
def plainOfData {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (hρ : IsRationalRep R₀ ρ)
    (htriv : ∀ g s, ρ (g, 1, s) = 1) (σ : W →ₗ[ℂ] W)
    (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    (D : S.Point → W →ₗ[ℂ] W) (δ : Fin ℓ → S.Field W W)
    (hcopy : ∀ k T, δ k T ≠ 0 → T ≠ ∅ ∧ ∀ a ∈ T, a.copy = k)
    (hD : S.IsTorusHomogeneous ρ σ ρ σ 1 (Forms.single ∅ D))
    (hδ : ∀ k, S.IsTorusHomogeneous ρ σ ρ σ 1 (δ k))
    (hfil : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ W), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k h, ∀ w ∈ Φ k, ρ h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, σ w ∈ Φ k) ∧
        ∀ c T z k, ∀ w ∈ Φ k, δ c T z w ∈ Φ (k + 1))
    (hsq : ∀ m ∈ S.cochains W,
      let tot := fun m => S.ce ρ m + S.act σ σ (Forms.single ∅ D) m + ∑ k, S.act σ σ (δ k) m
      tot (tot m) = fun T z => F z • m T z) :
    EquivariantFactorization S F (graded := false) where
  carrier := W
  rep := ρ
  rational := hρ
  sign := σ
  sign_sign := hσ
  sign_rep := hσρ
  diff := Forms.single ∅ D + ∑ k, δ k
  homogeneous := ⟨hD.add (Finset.sum_induction _ (S.IsTorusHomogeneous ρ σ ρ σ 1)
    (fun _ _ h h' => h.add h')
    (BorelSpace.IsHomogeneous.isTorusHomogeneous (BorelSpace.isHomogeneous_zero 1))
    fun k _ => hδ k), htriv⟩
  filtered := by
    obtain ⟨N, Φ, h₀, hN, h, hρ', hσ', hd⟩ := hfil
    refine ⟨N, Φ, h₀, hN, h, hρ', hσ', fun T hT z k w hw => ?_⟩
    rw [Pi.add_apply, Forms.single_apply_ne hT, zero_add, Finset.sum_apply, Finset.sum_apply,
      LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun c _ => hd c T z k w hw
  total_total := fun m hm => by
    have e : ∀ m, S.totalOp ρ σ (Forms.single ∅ D + ∑ k, δ k) m =
        S.ce ρ m + S.act σ σ (Forms.single ∅ D) m + ∑ k, S.act σ σ (δ k) m := fun m => by
      rw [BorelSpace.totalOp, BorelSpace.add_act, ← add_assoc]
      congr 1
      exact map_sum (AddMonoidHom.mk' (fun f : S.Field W W => S.act σ σ f m)
        fun f g => BorelSpace.add_act f g m) δ Finset.univ
    rw [e, e]
    exact hsq m hm
  diff_of_copy_ne := by
    rintro - T ⟨a, ha, b, hb, hab⟩
    rw [Pi.add_apply, Forms.single_apply_ne (Finset.ne_empty_of_mem ha), zero_add,
      Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => by_contra fun h => hab ?_
    rw [(hcopy k T h).2 a ha, (hcopy k T h).2 b hb]

/-- An operator without forms that commutes with `B^ℓ` is homogeneous of its parity. -/
theorem isTorusHomogeneous_single {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} {p : ℤ}
    {L : S.Point → W →ₗ[ℂ] W} (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W)
    (hpar : ∀ z w, σ (L z w) = (-1 : ℂ) ^ p • L z (σ w))
    (hL : ∀ (b : Fin ℓ → borelSubgroup n) z w,
      L (((1, b, 1) : EquivGroup G n ℓ) • z) (ρ (1, b, 1) w) = ρ (1, b, 1) (L z w)) :
    S.IsTorusHomogeneous ρ σ ρ σ p (Forms.single ∅ L) := by
  have h0 : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Forms.single ∅ L T = 0 := fun T hT =>
    Forms.single_apply_ne hT L
  refine ⟨fun T w => ?_, fun T z w => ?_, fun c T z w => ?_⟩ <;> by_cases hT : T = ∅
  · subst hT; simpa [Forms.single_apply_self] using hreg w
  · simp only [h0 T hT]
    exact Submodule.zero_mem _
  · subst hT; simp [Forms.single_apply_self, hpar]
  · simp [h0 T hT]
  · subst hT
    rw [Forms.single_apply_self, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul]
    exact hL (fun k => borelDiag (c k)) z w
  · simp [h0 T hT]

/-- A factorization whose differential commutes with `B^ℓ` is a plain one without corrections. -/
def plainOfStrict {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (hρ : IsRationalRep R₀ ρ)
    (htriv : ∀ g s, ρ (g, 1, s) = 1) (σ : W →ₗ[ℂ] W)
    (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    (D : S.Point → W →ₗ[ℂ] W) (hreg : ∀ w, (fun z => D z w) ∈ regularMaps S.ring W)
    (hodd : ∀ z w, σ (D z w) = -D z (σ w))
    (hD : ∀ (b : Fin ℓ → borelSubgroup n) z w,
      D (((1, b, 1) : EquivGroup G n ℓ) • z) (ρ (1, b, 1) w) = ρ (1, b, 1) (D z w))
    (hsq : ∀ z w, D z (D z w) = F z • w) :
    EquivariantFactorization S F (graded := false) :=
  plainOfData ρ hρ htriv σ hσ hσρ D 0 (fun _ _ h => absurd rfl h)
    (isTorusHomogeneous_single hreg (fun z w => by simp [hodd]) hD)
    (fun _ => BorelSpace.IsHomogeneous.isTorusHomogeneous (BorelSpace.isHomogeneous_zero 1))
    ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl,
      fun i j hij => by rcases i with _ | i <;> rcases j with _ | j <;> simp_all,
      fun k h w hw => by rcases k with _ | k <;> simp_all,
      fun k w hw => by rcases k with _ | k <;> simp_all,
      fun _ _ _ k _ _ => Submodule.zero_mem _⟩ fun m hm => by
    have hc := BorelSpace.ceOn_signedMap hρ hρ hreg (fun a t => hD _) Finset.univ hm
    simp only [BorelSpace.ce, BorelSpace.act_single_empty hσ hodd, Pi.zero_apply,
      BorelSpace.zero_act, Finset.sum_const_zero, add_zero]
    rw [BorelSpace.ceOn_add hρ (BorelSpace.ceOn_mem_cochains hρ hm)
      (BorelSpace.signedMap_mem_cochains hreg hm), BorelSpace.ceOn_ceOn hρ hm, hc,
      Forms.signedMap_add, Forms.signedMap_signedMap, zero_add, neg_add_cancel_left]
    funext T z
    exact hsq z _

end Plain

/-- The constant potential `1` has plain factorizations that are not zero, and no graded ones. -/
theorem constant_potential {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (S : BorelSpace G R₀ n ℓ) (z : S.Point) :
    (∃ X : EquivariantFactorization S (fun _ => 1) (graded := false), Nontrivial X.carrier) ∧
      ∀ X : EquivariantFactorization S (fun _ => 1), Subsingleton X.carrier := by
  refine ⟨⟨plainOfStrict (1 : Representation ℂ (EquivGroup G n ℓ) (ℂ × ℂ))
    (fun v => const_mem_regularMaps v) (fun _ _ => rfl) evenOdd (fun v => by simp [evenOdd])
    (fun _ _ => rfl) (fun _ => LinearMap.prod (LinearMap.snd ℂ ℂ ℂ) (LinearMap.fst ℂ ℂ ℂ))
    (fun v => const_mem_regularMaps (v.2, v.1)) (fun _ v => by simp [evenOdd]) (fun _ _ _ => rfl)
    fun _ v => (one_smul ℂ v).symm, (inferInstance : Nontrivial (ℂ × ℂ))⟩, fun X => ?_⟩
  by_contra h
  have : Nontrivial X.carrier := not_subsingleton_iff_nontrivial.1 h
  have h' := potential_weight X (1, 1, 1, Units.mk0 2 two_ne_zero) z
  norm_num at h'

section PlainExamples

open EquivariantFactorization FurtherNotions.EquivariantSplit

/-- A shift of weights for `T_sc` gives another graded factorization, and the same plain one. -/
theorem forget_shift :
    IsEmpty (plainObject ≅ constantObject muChar isRegularChar_mu
      fun _ => by simp [muChar, rootSubgroup]) ∧
    Nonempty (forget plainObject ≅
      forget (constantObject muChar isRegularChar_mu
        fun _ => by simp [muChar, rootSubgroup])) := by
  refine ⟨⟨fun i => ?_⟩, ⟨Iso.refl _⟩⟩
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let v : plainObject.carrier := ((1 : ℂ), (0 : ℂ))
  have h : Hom.field (𝟙 plainObject) ∅ p v = i.inv.field ∅ p (i.hom.field ∅ p v) := by
    rw [← comp_field_empty, i.hom_inv_id]
  have h0 : i.hom.field ∅ p v = 0 := hom_degree_zero i.hom v
  have h1 : Hom.field (𝟙 plainObject) ∅ p v = v := by
    rw [id_field, BorelSpace.idField, Forms.single_apply_self]
    rfl
  have h2 : v = 0 := h1.symm.trans (h.trans ((congrArg _ h0).trans (map_zero _)))
  exact one_ne_zero (congrArg Prod.fst h2)

/-- `T_sc` does not act on a plain factorization: no vector has the weight `μ`. -/
theorem plain_weight {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : EquivariantFactorization S F false)
    {w : X.carrier} (hw : ∀ s : ℂˣ × ℂˣ, X.rep (1, 1, s) w = (s.2 : ℂ) • w) : w = 0 := by
  have h := hw (1, Units.mk0 2 two_ne_zero)
  rw [X.homogeneous.2, Module.End.one_apply, Units.val_mk0, two_smul] at h
  exact left_eq_add.1 h

/-- There are split factorizations, graded and plain, with a correction `∂_l` in the roots of the
first copy and one `∂_r` in those of the second, and no other. -/
theorem split_exists (graded : Bool) :
    ∃ X : EquivariantFactorization twoCopies 0 graded,
      IsUnmixed X.diff ∧ ∀ k, copyPart X.diff k ≠ 0 := by
  have h := splitObject.diff_of_copy_ne rfl
  cases graded with
  | true => exact ⟨splitObject, h, copyPart_splitObject_ne⟩
  | false => exact ⟨forget splitObject, h, copyPart_splitObject_ne⟩

/-- There are factorizations, graded and plain, with a correction in the roots of both copies.  They
are not split. -/
theorem mixed_exists (graded : Bool) : ∃ X : MixedFactorization twoCopies 0 graded,
    ¬IsUnmixed X.diff ∧ ¬∃ Y, (unsplit twoCopies 0 graded).obj Y = X := by
  have h (X : MixedFactorization twoCopies 0 graded) (hX : ¬IsUnmixed X.diff) :
      ¬∃ Y, (unsplit twoCopies 0 graded).obj Y = X := by
    rintro ⟨Y, rfl⟩
    exact hX (Y.diff_of_copy_ne rfl)
  cases graded with
  | true => exact ⟨mixedObject, mixed_not_isUnmixed.1, h _ mixed_not_isUnmixed.1⟩
  | false => exact ⟨forget mixedObject, mixed_not_isUnmixed.1, h _ mixed_not_isUnmixed.1⟩

/-- A regular function that `B^ℓ` fixes acts on every plain factorization, whatever its weight for
`T_sc`. -/
theorem plain_function_acts {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : EquivariantFactorization S F false)
    {a : S.Point → ℂ} (ha : a ∈ S.ring)
    (hB : ∀ (b : Fin ℓ → borelSubgroup n) z, a (((1, b, 1) : EquivGroup G n ℓ) • z) = a z) :
    ∃ f : X ⟶ X, f.field = Forms.single ∅ fun z => a z • LinearMap.id := by
  have hmul : ∀ m, S.act X.sign X.sign (Forms.single ∅ fun z => a z • LinearMap.id) m =
      Forms.scalarMul (Forms.single ∅ a) m := fun m => by
    rw [BorelSpace.act, Forms.scalarMul, Forms.single_empty_mul, Forms.single_empty_mul]
    funext T z
    have h : ∀ k : ℕ, (conjParity X.sign X.sign ^ k) (a z • LinearMap.id) =
        a z • (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        ext w
        simp [X.sign_sign]
    simp [h]
  have hce : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (Forms.single ∅ a) = 0 := by
    rw [BorelSpace.ce, BorelSpace.ceOn_single_empty]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r a = 0 := by
      rw [BorelSpace.lie, show (fun t => S.mapRep 1 (rootSubgroup r t) a) = fun _ => a from
        funext fun t => funext fun z => by
          show a ((rootSubgroup r t)⁻¹ • z) = a z
          rw [rootSubgroup_inv]
          exact hB _ z]
      exact curveDeriv_const _
    rw [h]
    funext T z
    simp [Forms.ext_apply, Forms.single]
  have hs : Forms.totalSign LinearMap.id (Forms.single (∅ : Finset (Root n ℓ)) a) =
      Forms.single ∅ a := by
    rw [Forms.totalSign_single]
    simp
  exact ⟨⟨_, isTorusHomogeneous_single (fun w => smul_vec_mem_regularMaps ha w) (fun z w => by simp)
    fun b z w => by simp [hB], fun m hm => by
      rw [hmul, hmul, total, totalOp_scalarMul X.rational X.sign_sign X.isTorusHomogeneous.2.1
        (BorelSpace.single_mem_cochains ∅ (regularMaps_complex.2 ha)) hm, hce, hs]
      simp [Forms.scalarMul]⟩, rfl⟩

/-- For a plain factorization, the anticommutator of the total with an odd operator that commutes
with `B^ℓ` is a map homotopic to zero, whatever the weights of that operator for `T_sc`. -/
theorem plain_anticommutator {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : EquivariantFactorization S F false)
    (L : S.Point → X.carrier →ₗ[ℂ] X.carrier)
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring X.carrier)
    (hodd : ∀ z, X.sign ∘ₗ L z = -L z ∘ₗ X.sign)
    (hL : ∀ (b : Fin ℓ → borelSubgroup n) z w,
      L (((1, b, 1) : EquivGroup G n ℓ) • z) (X.rep (1, b, 1) w) = X.rep (1, b, 1) (L z w)) :
    ∃ f : X ⟶ X, (∀ z w, f.field ∅ z w = X.diff ∅ z (L z w) + L z (X.diff ∅ z w)) ∧
      homotopicOf false f (nullMap X X) := by
  replace hodd : ∀ z w, X.sign (L z w) = -L z (X.sign w) := fun z => LinearMap.congr_fun (hodd z)
  let h : S.Field X.carrier X.carrier := Forms.single ∅ L
  have hh : S.IsTorusHomogeneous X.rep X.sign X.rep X.sign (-1) h :=
    isTorusHomogeneous_single hreg (fun z w => by simp [hodd]) hL
  have hact : ∀ m, S.act X.sign X.sign h m = Forms.signedMap L m :=
    BorelSpace.act_single_empty X.sign_sign hodd
  have hce : ∀ m ∈ S.cochains X.carrier, S.ce X.rep (S.act X.sign X.sign h m) =
      -S.act X.sign X.sign h (S.ce X.rep m) := fun m hm => by
    rw [hact, hact]
    exact BorelSpace.ceOn_signedMap X.rational X.rational hreg (fun a t => hL _) _ hm
  let g : S.Field X.carrier X.carrier := S.compField X.sign X.sign X.diff h +
    S.compField X.sign X.sign h X.diff
  have hg : ∀ m ∈ S.cochains X.carrier, S.act X.sign X.sign g m =
      X.total (S.act X.sign X.sign h m) + S.act X.sign X.sign h (X.total m) := fun m hm => by
    simp only [g, BorelSpace.add_act, BorelSpace.act_compField X.sign_sign, total,
      BorelSpace.totalOp, BorelSpace.act_add, hce m hm]
    abel
  have hF : ∀ m, S.act X.sign X.sign h (S.potentialMul F m) =
      S.potentialMul F (S.act X.sign X.sign h m) := fun m => by
    rw [hact, hact]
    funext T z
    simp [Forms.signedMap, BorelSpace.potentialMul, smul_comm (F z)]
  have hmem : ∀ m ∈ S.cochains X.carrier, S.act X.sign X.sign h m ∈ S.cochains X.carrier :=
    fun m hm => BorelSpace.act_mem_cochains hh.1 hm
  let f : X ⟶ X :=
    { field := g
      homogeneous := BorelSpace.IsTorusHomogeneous.add
        (BorelSpace.IsTorusHomogeneous.comp X.isTorusHomogeneous hh X.sign_sign)
        (BorelSpace.IsTorusHomogeneous.comp hh X.isTorusHomogeneous X.sign_sign)
      comm := fun m hm => by
        have hm' := X.total_mem_cochains hm
        rw [hg _ hm', hg _ hm, X.total_add (X.total_mem_cochains (hmem _ hm)) (hmem _ hm'),
          show X.total (X.total m) = _ from X.total_total m hm,
          show X.total (X.total (S.act X.sign X.sign h m)) = _ from X.total_total _ (hmem _ hm),
          hF, add_comm] }
  refine ⟨f, fun z w => ?_, h, hh, fun m hm => ?_⟩
  · show g ∅ z w = _
    simp [g, BorelSpace.compField, Forms.mul, h, Forms.single_apply_self]
  · rw [show f.field - (nullMap X X).field = g from sub_zero g]
    exact hg m hm

/-- Multiplication by `x` is a map of the factorization `(x, y)` in the plain category, homotopic to
zero, while the identity is not; the graded factorization has only scalars as endomorphisms. -/
theorem plain_koszul :
    (∃ f : forget koszulXY ⟶ forget koszulXY, (∀ (z : space.Point) w, f.field ∅ z w = z.1 • w) ∧
      homotopicOf false f (nullMap _ _)) ∧
    ¬homotopicOf false (𝟙 (forget koszulXY)) (nullMap _ _) := by
  have hD : ∀ (z : space.Point) (v : ℂ × ℂ),
      (forget koszulXY).diff ∅ z v =
        (((1 : ℂ)⁻¹ * z.2.1 * v.2, 1 * z.1 * v.1) : ℂ × ℂ) := fun z v => by
    show Forms.single (∅ : Finset (Root 2 1)) (swapField _ _) ∅ z v = _
    rw [Forms.single_apply_self]
    rfl
  constructor
  · obtain ⟨f, hf, h⟩ := plain_anticommutator (forget koszulXY)
      (fun _ => LinearMap.prod (LinearMap.snd ℂ ℂ ℂ) 0)
      (fun v => const_mem_regularMaps ((v.2, 0) : ℂ × ℂ))
      (fun z => LinearMap.ext fun (v : ℂ × ℂ) => by
        show evenOdd ((v.2, 0) : ℂ × ℂ) = -((evenOdd v).2, 0)
        simp [evenOdd])
      (fun b z (v : ℂ × ℂ) => by
        show (((1 : ℂˣ) : ℂ) * v.2, (0 : ℂ)) = (_ * v.2, ((1 : ℂˣ) : ℂ) * 0)
        simp [lamChar, muChar, borelPart])
    refine ⟨f, fun z (w : ℂ × ℂ) => (hf z w).trans ((congrArg₂ (fun a b : ℂ × ℂ => a + b)
      (hD z (w.2, 0)) (congrArg (fun v : ℂ × ℂ => ((v.2, 0) : ℂ × ℂ)) (hD z w))).trans ?_), h⟩
    show _ = ((z.1 * w.1, z.1 * w.2) : ℂ × ℂ)
    simp
  · intro h
    let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
    have hp : (forget koszulXY).diff ∅ p = 0 :=
      LinearMap.ext fun (v : ℂ × ℂ) => (hD p v).trans (by simp [p]; rfl)
    obtain ⟨k, hk⟩ := homotopic_underlying h p
    have h' := hk ((1 : ℂ), (0 : ℂ))
    rw [hp, id_field, BorelSpace.idField, Forms.single_apply_self] at h'
    have h'' : ((1 : ℂ), (0 : ℂ)) - 0 = (0 : ℂ × ℂ) :=
      h'.trans ((zero_add _).trans (map_zero k))
    exact one_ne_zero (congrArg Prod.fst ((sub_zero _).symm.trans h''))

end PlainExamples

section Constructions

open EquivariantFactorization TensorProduct

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

/-- Factorizations of `F` and `F'` have a tensor product, which is a factorization of `F + F'` with
the differential `D ⊗ 1 + 1 ⊗ D'` and the corrections `∂ ⊗ 1 + 1 ⊗ ∂'`. -/
theorem tensor_exists (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    ∃ (Z : MixedFactorization S (F + F')) (e : X.carrier ⊗[ℂ] Y.carrier ≃ₗ[ℂ] Z.carrier),
      ∀ T z x y, Z.diff T z (e (x ⊗ₜ y)) =
        e (X.diff T z x ⊗ₜ y + (X.sign ^ (1 + T.card)) x ⊗ₜ Y.diff T z y) :=
  ⟨tensorObj X Y, LinearEquiv.refl ℂ _, fun _ _ _ _ => rfl⟩

theorem zpow_mem_ring {Z : Type*} {A : Subalgebra ℂ (Z → ℂ)} {a : Z → ℂ} (h : a ∈ A)
    (h' : (fun z => (a z)⁻¹) ∈ A) (k : ℤ) : (fun z => a z ^ k) ∈ A := by
  rcases k with k | k
  · convert pow_mem h k using 1
    funext z
    simp
  · convert pow_mem h' (k + 1) using 1
    funext z
    simp [zpow_negSucc]

/-- The shifts `q^k t^m` change the weights of `T_sc` and no differential. -/
theorem shift_exists (X : MixedFactorization S F) (k m : ℤ) :
    ∃ (Y : MixedFactorization S F) (e : X.carrier ≃ₗ[ℂ] Y.carrier),
      (∀ h w, Y.rep h (e w) = ((h.2.2.1 : ℂ) ^ k * (h.2.2.2 : ℂ) ^ m) • e (X.rep h w)) ∧
        ∀ T z w, Y.diff T z (e w) = e (X.diff T z w) := by
  have hr : ∀ a : EquivGroup G n ℓ → ℂ, a ∈ ({fun h => h.2.2.1, fun h => (h.2.2.1 : ℂ)⁻¹,
      fun h => h.2.2.2, fun h => (h.2.2.2 : ℂ)⁻¹} : Set _) → a ∈ equivGroupRing R₀ n ℓ :=
    fun a ha => Algebra.subset_adjoin (Or.inr ha)
  let χ : TwistCharacter R₀ n ℓ :=
    { char :=
        { toFun := fun h => h.2.2.1 ^ k * h.2.2.2 ^ m
          map_one' := by simp
          map_mul' := fun g h => by simp [mul_zpow, mul_mul_mul_comm] }
      regular := by
        have h₁ := zpow_mem_ring (hr _ (Or.inl rfl)) (hr _ (Or.inr (Or.inl rfl))) k
        have h₂ := zpow_mem_ring (hr _ (Or.inr (Or.inr (Or.inl rfl))))
          (hr _ (Or.inr (Or.inr (Or.inr rfl)))) m
        convert Subalgebra.mul_mem _ h₁ h₂ using 1
        funext h
        simp
      rootSubgroup_eq_one := fun a t => by simp [rootSubgroup] }
  exact ⟨X.twist χ, LinearEquiv.refl ℂ _, fun h w => by simp [χ, twistRep_apply], fun _ _ _ => rfl⟩

end Constructions

section Tensor

open EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

/-- The class of a tensor product of maps depends only on the classes of the two maps. -/
theorem classFunctor_map_tensorHom {X X' : MixedFactorization S F}
    {Y Y' : MixedFactorization S F'} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (hf : (classFunctor.map f : (classFunctor.obj X : LargeHomotopyCategory S F (split := false)) ⟶
      classFunctor.obj X') = classFunctor.map f')
    (hg : (classFunctor.map g : (classFunctor.obj Y : LargeHomotopyCategory S F' (split := false)) ⟶
      classFunctor.obj Y') = classFunctor.map g') :
    (classFunctor.map (tensorHom f g) : (classFunctor.obj (tensorObj X Y) :
      LargeHomotopyCategory S (F + F') (split := false)) ⟶ classFunctor.obj (tensorObj X' Y')) =
        classFunctor.map (tensorHom f' g') :=
  ((classFunctor_map_eq_iff _ _).2 (homotopic_tensorHom_left g
      ((classFunctor_map_eq_iff _ _).1 hf))).trans
    ((classFunctor_map_eq_iff _ _).2 (homotopic_tensorHom_right f'
      ((classFunctor_map_eq_iff _ _).1 hg)))

theorem compField_zero {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] (σ' : W' →ₗ[ℂ] W') (σ'' : W'' →ₗ[ℂ] W'')
    (g : S.Field W' W'') : S.compField σ' σ'' g (0 : S.Field W W') = 0 := by
  funext T z
  refine LinearMap.ext fun w => ?_
  simp [BorelSpace.compField_apply]

/-- The tensor product with a contractible factorization is contractible. -/
theorem isContractible_tensorObj {X : MixedFactorization S F} (hX : X.IsContractible)
    (Y : MixedFactorization S F') : (tensorObj X Y).IsContractible := by
  have h := classFunctor_map_tensorHom (f := 𝟙 X) (f' := nullMap X X) (hX.elim _ _)
    (g := 𝟙 Y) rfl
  have hl : S.leftField Y.carrier (0 : S.Field X.carrier X.carrier) = 0 :=
    funext fun T => funext fun z => LinearMap.rTensor_zero _
  have hz : (tensorHom (nullMap X X) (𝟙 Y)).field = 0 :=
    (congrArg (S.compField _ _ _) hl).trans (compField_zero _ _ _)
  rw [tensorHom_id, classFunctor.map_id] at h
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := classFunctor.map_surjective a
  obtain ⟨b, rfl⟩ := classFunctor.map_surjective b
  rw [← Category.id_comp (classFunctor.map a), ← Category.id_comp (classFunctor.map b), h,
    ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (Hom.ext ?_)
  rw [comp_field, comp_field, hz, compField_zero, compField_zero]

/-- The Koszul factorization `(x, y)`, with mixed corrections allowed. -/
abbrev koszulMixed : MixedFactorization space (fun z => z.1 * z.2.1) :=
  (FurtherNotions.EquivariantSplit.unsplit space _ true).obj koszulXY

/-- The tensor square of the Koszul factorization `(x, y)` is a factorization of `2 x y` that is not
contractible. -/
theorem koszul_tensor_not_isContractible : ¬(tensorObj koszulMixed koszulMixed).IsContractible := by
  intro h
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let u : koszulMixed.carrier := ((1 : ℂ), (0 : ℂ))
  have hd : koszulMixed.diff ∅ p = 0 := LinearMap.ext fun v => by
    show Forms.single (∅ : Finset (Root 2 1)) (swapField (fun z => 1 * z.1) fun z => 1⁻¹ * z.2.1)
      ∅ p v = 0
    rw [Forms.single_apply_self]
    exact Prod.ext (mul_eq_zero_of_left (mul_zero _) _) (mul_eq_zero_of_left (mul_zero _) _)
  have hu : u ⊗ₜ[ℂ] u ≠ 0 := fun hu => one_ne_zero (α := ℂ) <| (one_mul (1 : ℂ)).symm.trans <|
    congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
      TensorProduct.map (LinearMap.fst ℂ ℂ ℂ) (LinearMap.fst ℂ ℂ ℂ)) hu
  refine classFunctor_id_ne (X := tensorObj koszulMixed koszulMixed) (z := p) ?_ hu (h.elim _ _)
  show (koszulMixed.diff ∅ p).rTensor koszulMixed.carrier +
    TensorProduct.map (koszulMixed.sign ^ ((1 : ℤ) + (∅ : Finset (Root 2 1)).card).natAbs)
      (koszulMixed.diff ∅ p) = 0
  rw [hd, LinearMap.rTensor_zero, TensorProduct.map_zero_right, add_zero]

end Tensor

section Splitting

open EquivariantFactorization OblomkovRozansky

/-- A push-forward has no mixed corrections if the factorization has none in the other copies. -/
theorem isUnmixed_pushObj {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : S'.Projection S)
    {F : S.Point → ℂ} (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (hX : ∀ T : Finset (Root n (ℓ + 1)), (∃ a ∈ T, ∃ b ∈ T, a.copy ≠ P.copy ∧ b.copy ≠ P.copy ∧
      a.copy ≠ b.copy) → X.diff T = 0) : IsUnmixed (P.pushObj X).diff := by
  rintro U ⟨a, ha, b, hb, hab⟩
  funext x
  refine LinearMap.ext fun (w : P.fibreModule X.rep) =>
    Subtype.ext (funext fun V => funext fun y => ?_)
  show Root.joinSign P.copy U V • (S'.ceOn X.rep {P.copy} (P.fibreConst X.rep w) +
    S'.act X.sign X.sign X.diff (P.fibreConst X.rep w)) (Root.join P.copy U V)
      (P.equiv.symm (x, y)) = 0
  rw [Pi.add_apply, Pi.add_apply, P.ceOn_copy_fibreConst_join w (Finset.ne_empty_of_mem ha),
    zero_add, BorelSpace.act, Forms.mul]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun T _ => smul_eq_zero_of_right _ ?_)
  by_cases hT : Root.outer P.copy a ∈ T ∧ Root.outer P.copy b ∈ T
  · rw [hX T ⟨_, hT.1, _, hT.2, Fin.succAbove_ne _ _, Fin.succAbove_ne _ _,
      fun h => hab (Fin.succAbove_right_injective h)⟩]
    simp
  · obtain ⟨U', V', h⟩ : ∃ U' V', Root.join P.copy U' V' = Root.join P.copy U V \ T :=
      ⟨_, _, Root.join_parts P.copy _⟩
    rw [← h, BorelSpace.Projection.fibreConst_join, if_neg, map_zero]
    rintro rfl
    refine hT ⟨by_contra fun hT => ?_, by_contra fun hT => ?_⟩
    · have := h ▸ Finset.mem_sdiff.2 ⟨(Root.outer_mem_join P.copy (V := V)).2 ha, hT⟩
      simp [Root.outer_mem_join] at this
    · have := h ▸ Finset.mem_sdiff.2 ⟨(Root.outer_mem_join P.copy (V := V)).2 hb, hT⟩
      simp [Root.outer_mem_join] at this

section Pullback

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S' : BorelSpace G R₀ n ℓ'}
  {S : BorelSpace G R₀ n ℓ} (φ : S'.Morphism S) {W : Type} [AddCommGroup W] [Module ℂ W]

omit [Module ℂ W] in
/-- A pullback has no corrections in the roots of a copy that is not chosen. -/
theorem comap_eq_zero (m : Finset (Root n ℓ) → S.Point → W) {T : Finset (Root n ℓ')}
    {a : Root n ℓ'} (ha : a ∈ T) (h : a.copy ∉ Set.range φ.copies) : φ.comap m T = 0 :=
  Forms.comap_apply_of_forall_ne _ _ fun U hU => by
    subst hU
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact h ⟨b.copy, rfl⟩

/-- The correction of a copy pulls back to the correction of the copy that is its image. -/
theorem comap_copyPart (d : S.Field W W) (k : Fin ℓ) :
    φ.comap (copyPart d k) = copyPart (φ.comap d : S'.Field W W) (φ.copies k) := by
  funext T z
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    have hc : (U.map (Root.mapCopy φ.copies) ≠ ∅ ∧
        ∀ a ∈ U.map (Root.mapCopy φ.copies), a.copy = φ.copies k) ↔
        U ≠ ∅ ∧ ∀ a ∈ U, a.copy = k := by
      rw [Ne, Finset.map_eq_empty, Finset.forall_mem_map]
      exact and_congr_right fun _ => forall₂_congr fun a _ => φ.copies.injective.eq_iff
    rw [copyPart, BorelSpace.Morphism.comap, BorelSpace.Morphism.comap, Forms.comap_apply_map,
      Forms.comap_apply_map]
    exact if_congr hc.symm rfl rfl
  · push Not at h
    rw [copyPart, BorelSpace.Morphism.comap, BorelSpace.Morphism.comap,
      Forms.comap_apply_of_forall_ne _ _ h, Forms.comap_apply_of_forall_ne _ _ h]
    simp

theorem copyPart_comap_of_notMem (d : S.Field W W) {k : Fin ℓ'} (hk : k ∉ Set.range φ.copies) :
    copyPart (φ.comap d : S'.Field W W) k = 0 := by
  funext T z
  refine ite_eq_right_iff.2 fun ⟨hT, h⟩ => ?_
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hT
  rw [comap_eq_zero φ d ha (h a ha ▸ hk)]
  rfl

theorem isUnmixed_comap {d : S.Field W W} (hd : IsUnmixed d) :
    IsUnmixed (φ.comap d : S'.Field W W) := by
  rintro T ⟨a, ha, b, hb, hab⟩
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
    rw [BorelSpace.Morphism.comap, Forms.comap_apply_map,
      hd U ⟨a, ha', b, hb', fun h => hab (congrArg φ.copies h)⟩]
    rfl
  · push Not at h
    exact Forms.comap_apply_of_forall_ne _ _ h

end Pullback

open scoped TensorProduct in
/-- The factorization `Z` on `𝒳_3` is the tensor product of the pullbacks of `(M, D, ∂_l, ∂_r)` and
`(N, E, δ_l, δ_r)`, with the corrections `∂_l`, `∂_r + δ_l` and `δ_r`. -/
def IsKernelOf {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    (Z : MixedFactorization (configurationSpace n 3)
      fun z => potential n ((proj13 n).toMorphism.toFun z)) : Prop :=
  ∃ e : X.carrier ⊗[ℂ] Y.carrier ≃ₗ[ℂ] Z.carrier, ∀ T z x y,
    copyPart Z.diff 0 T z (e (x ⊗ₜ y)) = e ((proj12 n).comap (copyPart X.diff 0) T z x ⊗ₜ y) ∧
    copyPart Z.diff 1 T z (e (x ⊗ₜ y)) = e ((proj12 n).comap (copyPart X.diff 1) T z x ⊗ₜ y +
      (X.sign ^ (1 + T.card)) x ⊗ₜ (proj23 n).comap (copyPart Y.diff 0) T z y) ∧
    copyPart Z.diff 2 T z (e (x ⊗ₜ y)) =
      e ((X.sign ^ (1 + T.card)) x ⊗ₜ (proj23 n).comap (copyPart Y.diff 1) T z y)

open scoped TensorProduct in
theorem kernel_exists {n : ℕ}
    (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    (hX : IsUnmixed X.diff) (hY : IsUnmixed Y.diff) :
    ∃ Z, IsUnmixed Z.diff ∧ IsKernelOf X Y Z := by
  let K := convolutionKernel X Y
  have hK : ∀ k T z (x : X.carrier) (y : Y.carrier), copyPart K.diff k T z (x ⊗ₜ[ℂ] y) =
      copyPart ((proj12 n).comap X.diff : (configurationSpace n 3).Field _ _) k T z x ⊗ₜ[ℂ] y +
        (X.sign ^ (1 + T.card)) x ⊗ₜ[ℂ]
          copyPart ((proj23 n).comap Y.diff : (configurationSpace n 3).Field _ _) k T z y := by
    intro k T z x y
    by_cases h : T ≠ ∅ ∧ ∀ a ∈ T, a.copy = k
    · rw [copyPart, if_pos h, copyPart, if_pos h, copyPart, if_pos h]
      rfl
    · rw [copyPart, if_neg h, copyPart, if_neg h, copyPart, if_neg h]
      simp
      rfl
  have h₄ : (0 : Fin 3) ∉ Set.range (proj23 n).copies := by
    rintro ⟨k, hk⟩
    exact Fin.succAbove_ne 0 k hk
  have h₅ : (2 : Fin 3) ∉ Set.range (proj12 n).copies := by
    rintro ⟨k, hk⟩
    exact Fin.succAbove_ne 2 k hk
  have hu : IsUnmixed K.diff := by
    intro T hT
    funext z
    show ((proj12 n).comap X.diff T z).rTensor _ +
      TensorProduct.map _ ((proj23 n).comap Y.diff T z) = 0
    rw [isUnmixed_comap _ hX T hT, isUnmixed_comap _ hY T hT]
    exact (congrArg₂ (· + ·) (LinearMap.rTensor_zero _) (TensorProduct.map_zero_right _)).trans
      (add_zero 0)
  refine ⟨K, hu, LinearEquiv.refl ℂ _, fun T z x y =>
    ⟨(hK 0 T z x y).trans ?_, (hK 1 T z x y).trans ?_, (hK 2 T z x y).trans ?_⟩⟩
  · rw [copyPart_comap_of_notMem _ _ h₄, comap_copyPart]
    exact (congrArg (_ + ·) (TensorProduct.tmul_zero _ _)).trans (add_zero _)
  · rw [comap_copyPart, comap_copyPart]
    rfl
  · rw [copyPart_comap_of_notMem _ _ h₅, comap_copyPart]
    exact (congrArg (· + _) (TensorProduct.zero_tmul _ _)).trans (zero_add _)

/-- The corrections of a convolution are a sum of one for each of its two copies. -/
theorem isUnmixed_convolutionObj {n : ℕ}
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    IsUnmixed (convolutionObj X Y).diff := by
  have key : ∀ (T : Finset (Root n 3)), ∀ a ∈ T, ∀ b ∈ T, a.copy = 0 → b.copy = 2 →
      (convolutionKernel X Y).diff T = 0 := fun T a ha b hb ha' hb' => by
    funext z
    have h₁ := comap_eq_zero (proj12 n) X.diff hb (by
      rintro ⟨k, hk⟩
      exact Fin.succAbove_ne 2 k (hk.trans hb'))
    have h₂ := comap_eq_zero (proj23 n) Y.diff ha (by
      rintro ⟨k, hk⟩
      exact Fin.succAbove_ne 0 k (hk.trans ha'))
    show ((proj12 n).comap X.diff T z).rTensor _ +
      TensorProduct.map _ ((proj23 n).comap Y.diff T z) = 0
    rw [h₁, h₂]
    exact (congrArg₂ (· + ·) (LinearMap.rTensor_zero _) (TensorProduct.map_zero_right _)).trans
      (add_zero 0)
  refine isUnmixed_pushObj (proj13 n) (convolutionKernel X Y) ?_
  rintro T ⟨a, ha, b, hb, ha', hb', hab⟩
  have h : ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 := by decide
  rcases h _ ha' with h₀ | h₀ <;> rcases h _ hb' with h₁ | h₁
  · exact absurd (h₀.trans h₁.symm) hab
  · exact key T a ha b hb h₀ h₁
  · exact key T b hb a ha h₁ h₀
  · exact absurd (h₀.trans h₁.symm) hab

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool}

/-- Every factorization is isomorphic, in the homotopy category, to one without corrections. -/
theorem exists_strict_iso (X : MixedFactorization S F graded) :
    ∃ Y : MixedFactorization S F graded, (∀ T, T ≠ ∅ → Y.diff T = 0) ∧
      Nonempty ((classFunctor.obj Y : LargeHomotopyCategory S F graded (split := false)) ≅
        classFunctor.obj X) :=
  ⟨FurtherTheory.EquivariantSplitting.strictObject X, fun _ hT => Forms.single_apply_ne hT _,
    ⟨@asIso _ _ _ _ _ (FurtherTheory.EquivariantSplitting.isIso_fromStrict X)⟩⟩

open FurtherNotions.EquivariantSplit in
/-- The split factorizations, with one correction for each copy of `B`, and the homotopy classes of
maps form a category equivalent to that of all factorizations. -/
theorem exists_split_equivalence :
    ∃ E : LargeHomotopyCategory S F graded ≌ LargeHomotopyCategory S F graded (split := false),
      ∀ X, E.functor.obj ((CategoryTheory.Quotient.functor _).obj X) =
        classFunctor.obj ((unsplit S F graded).obj X) :=
  have := isEquivalence_split S F graded
  ⟨(unsplitHomotopy S F graded).asEquivalence, fun _ => rfl⟩

open FurtherTheory in
/-- The Koszul factorization `K(I₋₋)` with the rows `[g_ji | β]` for `i < j`, from which the unit of
convolution on `n` strands comes.  The group acts on the generators in some way. -/
def IsReducedUnit {n : ℕ}
    (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) : Prop :=
  ∃ β ρ, Nonempty (KoszulPresentation
    (fun (k : Root n 1) (z : ReducedPoint n) => z.g.val k.col k.row) β ρ K)

theorem exists_isReducedUnit (n : ℕ) : ∃ K, IsReducedUnit (n := n) K :=
  have ⟨_, ⟨β, K, w, h, _⟩, _⟩ := exists_hasUnitMatrix n
  ⟨K, β, FurtherTheory.weightAction w, h⟩

open FurtherTheory FurtherNotions.EquivariantSplit in
/-- On three strands `K(I₋₋)` is not split, that is, not given by data `(M, D, ∂_l, ∂_r)`: some
correction involves roots of both copies. -/
theorem reducedUnit_not_split {K} (hK : IsReducedUnit (n := 3) K) : ¬IsUnmixed K.diff ∧
    ¬∃ Y, (unsplit (reducedSpace 3) _ true).obj Y = K := by
  obtain ⟨β, ρ, ⟨P⟩⟩ := hK
  obtain ⟨T, hT, h⟩ := FurtherNotions.MixedCorrections.exists_mixed_correction P
  refine ⟨fun hK => h (hK T hT), ?_⟩
  rintro ⟨Y, rfl⟩
  exact h (Y.diff_of_copy_ne rfl T hT)

/-- On two or more strands the representation of a convolution has infinite dimension. -/
theorem convolution_not_finite {n : ℕ} (hn : 2 ≤ n)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) [Nontrivial X.carrier]
    [Nontrivial Y.carrier] : ¬Module.Finite ℂ (convolutionObj X Y).carrier :=
  FurtherNotions.OblomkovRozansky.not_finite_convolutionObj hn X Y

open FurtherTheory.EquivariantResolution in
/-- Each `D_tot = D + d_ce + ∂` with square `F` on a free resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M`, with any
operator `∂` that lowers the degree in `Λ 𝔫^ℓ`, comes from exactly one factorization. -/
theorem existsUnique_of_total {F : S.ring} (Y : ResolvedFactorization S F graded) :
    ∃! X : MixedFactorization S F.1 graded, ofFactorization X = Y :=
  bijective_ofFactorization.existsUnique Y

open FurtherTheory.EquivariantResolution in
/-- The morphisms are the homotopy classes of the maps `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M → U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M'` of
free resolutions that commute with `U(𝔫^ℓ)` and with the total differentials. -/
theorem exists_resolution_equivalence (F : S.ring) :
    ∃ E : LargeHomotopyCategory S F.1 graded (split := false) ≌ CategoryTheory.Quotient
        (ResolvedFactorization.homotopic (S := S) (F := F) (graded := graded)),
      ∀ X, E.functor.obj (classFunctor.obj X) =
        (CategoryTheory.Quotient.functor _).obj (ofFactorization X) :=
  have := isEquivalence_toResolvedHomotopy S F graded
  ⟨(toResolvedHomotopy S F graded).asEquivalence, fun _ => rfl⟩

open FurtherTheory.EquivariantResolution in
/-- The factorizations with finite-dimensional representations are the modules `M` with a total
differential on `CE ⊗ M` for which `M` comes from a finite-dimensional representation, and the
morphisms are the homotopy classes of maps of resolutions. -/
theorem exists_finite_resolution_equivalence (F : S.ring) :
    ∃ E : EquivariantHomotopyCategory S F.1 graded (split := false) ≌ ObjectProperty.FullSubcategory
        fun Y : CategoryTheory.Quotient
          (ResolvedFactorization.homotopic (S := S) (F := F) (graded := graded)) =>
            Module.Finite ℂ Y.as.base.carrier,
      ∀ X, (E.functor.obj X).obj =
        (CategoryTheory.Quotient.functor _).obj (ofFactorization X.obj.as) := by
  let P : ObjectProperty (LargeHomotopyCategory S F.1 graded (split := false)) := fun X =>
    Module.Finite ℂ X.as.carrier
  let Q : ObjectProperty (CategoryTheory.Quotient
      (ResolvedFactorization.homotopic (S := S) (F := F) (graded := graded))) := fun Y =>
    Module.Finite ℂ Y.as.base.carrier
  have := isEquivalence_toResolvedHomotopy S F graded
  let T := P.ι ⋙ toResolvedHomotopy S F graded
  have h : (Q.lift T fun X => X.property).IsEquivalence := by
    refine ⟨.of_comp_iso (Q.liftCompιIso T _), .of_comp_faithful_iso (Q.liftCompιIso T _),
      ⟨fun Y => ?_⟩⟩
    obtain ⟨X, hX⟩ := surjective_ofFactorization Y.obj.as
    have hf : Module.Finite ℂ (ofFactorization X).base.carrier := hX ▸ Y.property
    exact ⟨⟨classFunctor.obj X, hf⟩,
      ⟨Q.isoMk ((CategoryTheory.Quotient.functor _).mapIso (eqToIso hX))⟩⟩
  exact ⟨(Q.lift T fun X => X.property).asEquivalence, fun _ => rfl⟩

open FurtherTheory.EquivariantResolution in
/-- The maps are the linear `Ψ : CE ⊗ M → CE ⊗ M'` that commute with `U(𝔫^ℓ)` and with the totals
and are given on `Λ 𝔫^ℓ ⊗ M`, as the corrections are. -/
theorem existsUnique_map_iff {X Y : MixedFactorization S F graded}
    (Ψ : Resolved X →ₗ[ℂ] Resolved Y) : (∃! f : X ⟶ Y, mapResolved f = Ψ) ↔
      IsResolvedMap X Y 0 Ψ ∧ (∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) ∧
        ∀ t ∈ constants n ℓ _, Ψ t ∈ constants n ℓ _ := by
  refine ⟨?_, fun ⟨h, h', h''⟩ => ?_⟩
  · rintro ⟨f, rfl, -⟩
    exact ⟨isResolvedMap_mapResolved f, mapResolved_comm f, resMap_mem_constants 0 _⟩
  · obtain ⟨f, rfl⟩ := exists_mapResolved_eq h h' h''
    exact ⟨f, rfl, fun g hg => mapResolved_injective hg⟩

open FurtherTheory.EquivariantResolution in
/-- Every linear `Ψ : CE ⊗ M → CE ⊗ M'` that commutes with `U(𝔫^ℓ)` and with the totals is homotopic
to one of these maps. -/
theorem exists_homotopic_map {F : S.ring} {X Y : MixedFactorization S F.1 graded}
    {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (hΨ : IsResolvedMap X Y 0 Ψ)
    (h : ∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) : ∃ (f : X ⟶ Y) (k : _),
      IsResolvedMap X Y (-1) k ∧
        ∀ t, mapResolved f t - Ψ t = resTotal Y (k t) + k (resTotal X t) :=
  exists_mapResolved_homotopic hΨ h

open FurtherTheory.EquivariantResolution in
/-- Two maps are homotopic exactly if `Ψ - Ψ' = D'_tot h + h D_tot` for a map `h : CE ⊗ M → CE ⊗ M'`
that commutes with `U(𝔫^ℓ)`. -/
theorem homotopicOf_iff_resolved {F : S.ring} {X Y : MixedFactorization S F.1 graded}
    {f g : X ⟶ Y} : homotopicOf graded f g ↔ ∃ h, IsResolvedMap X Y (-1) h ∧
      ∀ t, mapResolved f t - mapResolved g t = resTotal Y (h t) + h (resTotal X t) :=
  homotopicOf_iff_mapResolved

open FurtherTheory.EquivariantResolution in
open scoped TensorProduct in
/-- The complex `CE` is `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`: the differential of `u ⊗ x₀ ∧ ⋯ ∧ x_p` is the sum of the
terms in which `x_i` moves to `u`, of sign `(-1) ^ i`, and of those in which `[x_i, x_j]` moves to
the front, of sign `(-1) ^ (i + j)`, for `i < j`. -/
theorem exists_ce_equiv (n ℓ : ℕ) :
    ∃ e : Env n ℓ ⊗[ℂ] ExteriorAlgebra ℂ (nilradical n ℓ) ≃ₗ[Env n ℓ] Chains n ℓ,
      ∀ (u : Env n ℓ) (L : List (nilradical n ℓ)),
        ceChain (e (u ⊗ₜ (L.map (ExteriorAlgebra.ι ℂ)).prod)) = e (
          ∑ i : Fin L.length, (-1 : ℂ) ^ (i : ℕ) • (u * UniversalEnvelopingAlgebra.ι ℂ L[i]) ⊗ₜ
            ((L.eraseIdx i).map (ExteriorAlgebra.ι ℂ)).prod +
          ∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then (-1 : ℂ) ^ (i + j : ℕ) • u ⊗ₜ
            (ExteriorAlgebra.ι ℂ ⁅L[i], L[j]⁆ *
              (((L.eraseIdx j).eraseIdx i).map (ExteriorAlgebra.ι ℂ)).prod) else 0) :=
  ⟨FurtherNotions.ChevalleyEilenberg.resolutionEquiv,
    FurtherNotions.ChevalleyEilenberg.ceChain_resolutionEquiv⟩

end Splitting

section Bracket

/-- The group with one copy of the Borel subgroup of `GL 3`. -/
abbrev H₃ : Type := EquivGroup Unit 3 1

/-- The trivial action on a point. -/
abbrev fixedAction₃ : MulAction H₃ Unit where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A point, with one copy of the Borel subgroup of `GL 3`. -/
abbrev pointThree : BorelSpace Unit R 3 1 where
  Point := Unit
  action := fixedAction₃
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ ha := snd_mem_prodRing ha

/-- The standard representation of the Borel subgroup of `GL 3`. -/
def standardRep : Representation ℂ H₃ (Fin 3 → ℂ) where
  toFun h := Matrix.mulVecLin ((h.2.1 0 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)
  map_one' := by simp; rfl
  map_mul' g h := by simp [Matrix.mulVecLin_mul]; rfl

theorem standardRep_apply (h : H₃) (v : Fin 3 → ℂ) :
    standardRep h v = Matrix.mulVec ((h.2.1 0 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) v :=
  rfl

theorem isRationalRep_standardRep : IsRationalRep R standardRep := fun v => by
  have := Submodule.sum_mem _ fun (p : Fin 3 × Fin 3) (_ : p ∈ Finset.univ) =>
    smul_vec_mem_regularMaps (R := equivGroupRing R 3 1)
      (a := fun h : H₃ => ((h.2.1 0 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) p.1 p.2)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p.1, p.2), rfl⟩))))
      (Pi.single p.1 (v p.2) : Fin 3 → ℂ)
  convert this using 1
  funext h i
  simp [standardRep_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type,
    Pi.single_apply, Fin.sum_univ_three]

/-- The standard representation of the Borel subgroup of `GL 3`, with no differential. -/
def standardThree {split : Bool} : EquivariantFactorization pointThree 0 true split :=
  EquivariantFactorization.ofStrict pointThree 0 standardRep isRationalRep_standardRep
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) 0 (fun _ => Submodule.zero_mem _)
    (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ => by simp)

/-- The standard representation with no differential is a factorization of `0`: the terms in two
roots of the square of the differential cancel only with the bracket of the two roots. -/
theorem standardThree_is_object :
    ∃ (X : EquivariantFactorization pointThree 0) (e : X.carrier ≃ₗ[ℂ] (Fin 3 → ℂ)),
      (∀ h w, e (X.rep h w) = standardRep h (e w)) ∧ X.diff = 0 :=
  ⟨standardThree, LinearEquiv.refl ℂ _, fun _ _ => rfl, funext fun _ => ite_self _⟩

/-- A root subgroup adds a multiple of one coordinate to another. -/
theorem standardRep_rootSubgroup (a : Root 3 1) (t : ℂ) (v : Fin 3 → ℂ) :
    standardRep (rootSubgroup a t) v = v + t • Pi.single a.row (v a.col) := by
  have h : (rootSubgroup (G := Unit) a t).2.1 0 = borelTransvection a.row a.col a.row_lt_col t := by
    rw [Subsingleton.elim 0 a.copy]
    exact Function.update_self _ _ _
  rw [standardRep_apply, h]
  show Matrix.mulVec (Matrix.transvection a.row a.col t) v = _
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq]
  simp [← Pi.single_smul]

/-- The complex conjugate of the standard representation is no factorization: the action has to be
algebraic. -/
theorem conjugate_is_not_object :
    ¬∃ (X : EquivariantFactorization pointThree 0) (e : X.carrier ≃ₗ[ℂ] (Fin 3 → ℂ)),
      ∀ h w, e (X.rep h w) = star (standardRep h (star (e w))) := by
  rintro ⟨X, e, he⟩
  let a : Root 3 1 := ⟨0, 0, 1, by decide⟩
  have h := comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := Unit) a t)
    (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf)
    (X.rational (e.symm (Pi.single 1 1)))
  have h' := regularMaps_complex.1 (linearMap_comp_mem_regularMaps
    ((LinearMap.proj 0).comp e.toLinearMap) h)
  have e' : (fun t : ℂ => (LinearMap.proj 0 ∘ₗ e.toLinearMap)
      (X.rep (rootSubgroup a t) (e.symm (Pi.single 1 1)))) = star := funext fun t => by
    simp [he, standardRep_rootSubgroup, a]
  rw [e'] at h'
  obtain ⟨c, hc⟩ := exists_hasDerivAt_of_mem_polyRing h' 0
  have h₁ := (HasDerivAt.comp_ofReal (z := 0) (by simpa using hc)).unique
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.congr_of_eventuallyEq (.of_forall fun y => by simp))
  have h₂ := (HasDerivAt.const_mul (-Complex.I) hc).unique ((HasDerivAt.comp_of_eq (0 : ℂ) hc
    (HasDerivAt.const_mul Complex.I (hasDerivAt_id (0 : ℂ))) (by simp)).congr_of_eventuallyEq
      (.of_forall fun y => by simp))
  simp [h₁, Complex.ext_iff] at h₂
  norm_num at h₂

/-- The standard representation has no parity that alternates: a parity commutes with the group. -/
theorem alternating_parity_is_not_object :
    ¬∃ (X : EquivariantFactorization pointThree 0) (e : X.carrier ≃ₗ[ℂ] (Fin 3 → ℂ)),
      (∀ h w, e (X.rep h w) = standardRep h (e w)) ∧
        ∀ w i, e (X.sign w) i = (-1) ^ i.val * e w i := by
  rintro ⟨X, e, he, hs⟩
  have h := congrArg (fun w => e w 0)
    (X.sign_rep (rootSubgroup ⟨0, 0, 1, by decide⟩ 1) (e.symm (Pi.single 1 1)))
  norm_num [hs, he, standardRep_rootSubgroup] at h

open FurtherTheory.EquivariantSplitting in
/-- The action of the unipotent radical may be moved to the corrections: the standard representation
is isomorphic to its restriction to the torus, with the matrix units of the roots as corrections. -/
theorem standardThree_torusForm :
    ∃ (Y : MixedFactorization pointThree 0) (e : Y.carrier ≃ₗ[ℂ] (Fin 3 → ℂ)),
      (∀ a t, Y.rep (rootSubgroup a t) = 1) ∧
        (∀ a z w, e (Y.diff {a} z w) = Pi.single a.row (e w a.col)) ∧
          Nonempty (Y ≅ standardThree) := by
  let Φ (k : ℕ) : Submodule ℂ (Fin 3 → ℂ) := Submodule.pi {i | 3 ≤ i.val + k} fun _ => ⊥
  have hu (a : Root 3 1) (t : ℂ) (k : ℕ) (v : Fin 3 → ℂ) (hv : v ∈ Φ k) :
      standardRep (rootSubgroup a t) v - v ∈ Φ (k + 1) := fun i hi => by
    have := a.row_lt_col
    rw [standardRep_rootSubgroup, add_sub_cancel_left, Pi.smul_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      rw [show v a.col = 0 from hv a.col (by simp at hi ⊢; omega), smul_zero]
      exact Submodule.zero_mem _
    · rw [smul_zero]
      exact Submodule.zero_mem _
  have hd (a : Root 3 1) (w : Fin 3 → ℂ) :
      curveDeriv (fun t => standardRep (rootSubgroup a t) w) = Pi.single a.row (w a.col) :=
    (congrArg curveDeriv (funext fun t => standardRep_rootSubgroup a t w)).trans
      (curveDeriv_affine w _)
  have h₀ (T : Finset (Root 3 1)) (z : pointThree.Point) (w : Fin 3 → ℂ) :
      Forms.single ∅ (0 : pointThree.Point → (Fin 3 → ℂ) →ₗ[ℂ] Fin 3 → ℂ) T z w = 0 := by
    by_cases hT : T = ∅ <;> simp [Forms.single, hT]
  have h : IsUnipotentFiltration standardThree 3 Φ :=
    { zero := top_unique fun v _ i hi => absurd i.2 (not_lt.2 hi)
      last := bot_unique fun v hv => funext fun i => hv i (Nat.le_add_left _ _)
      antitone := fun i j hij v hv l hl => hv l (le_trans hl (Nat.add_le_add_left hij _))
      rep := fun k g (v : Fin 3 → ℂ) hv i hi => by
        show ∑ j, (g.2.1 0 : GL (Fin 3) ℂ).val i j * v j = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases lt_or_ge j i with h | h
        · exact (congrArg (· * v j) ((g.2.1 0).2 h)).trans (zero_mul _)
        · rw [show v j = 0 from hv j (le_trans hi (Nat.add_le_add_right h k)), mul_zero]
      sign := fun _ _ hw => hw
      diff := fun T _ z k w _ => (h₀ T z w).symm ▸ Submodule.zero_mem (Φ (k + 1))
      unipotent := hu }
  refine ⟨torusForm h, LinearEquiv.refl ℂ _, comp_torusProj_rootSubgroup,
    fun a z (w : Fin 3 → ℂ) => ?_, ⟨torusFormIso h⟩⟩
  show Forms.single ∅ (0 : pointThree.Point → (Fin 3 → ℂ) →ₗ[ℂ] Fin 3 → ℂ) {a} z w +
    actionField pointThree isRationalRep_standardRep {a} z w = Pi.single a.row (w a.col)
  rw [h₀, zero_add, actionField_singleton, hd]

end Bracket

section SeveralRoots

theorem ce_single_univ {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (f : S.Point → W) :
    S.ce ρ (Forms.single Finset.univ f) = 0 := by
  have h (a : Root n ℓ) : S.lieForm ρ a (Forms.single Finset.univ f) =
      Forms.single Finset.univ (S.lie ρ a f) := by
    funext T
    by_cases hT : T = Finset.univ
    · subst hT
      simp [BorelSpace.lieForm, Forms.single_apply_self]
    · simp [BorelSpace.lieForm, Forms.single_apply_ne hT]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [h, Forms.ext_single, if_pos (Finset.mem_univ a), zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Forms.int_single, if_pos (Finset.mem_univ a), Forms.ext_single, if_pos]
  · exact Forms.mul_zero _ _ _
  · simp [Root.ext_iff, j.2.1.ne']

theorem act_single_univ {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W] (σ : W →ₗ[ℂ] W)
    (c : S.Point → W →ₗ[ℂ] W) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ (Forms.single Finset.univ c) m =
      Forms.single Finset.univ fun z => c z (m ∅ z) := by
  funext T z
  by_cases hT : T = Finset.univ
  · subst hT
    rw [BorelSpace.act, Forms.mul, Finset.sum_eq_single Finset.univ]
    · simp [Forms.single_apply_self]
    · intro U _ hU
      simp [Forms.single_apply_ne hU]
    · simp
  · rw [Forms.single_apply_ne hT, BorelSpace.act, Forms.mul]
    refine Finset.sum_eq_zero fun U hU => ?_
    have h : U ≠ Finset.univ := by
      rintro rfl
      exact hT (Finset.univ_subset_iff.1 (Finset.mem_powerset.1 hU))
    simp [Forms.single_apply_ne h]

/-- A constant correction in all the roots has square zero. -/
theorem total_single_univ {n ℓ : ℕ} [Nonempty (Root n ℓ)] {G : Type} [Group G]
    {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W)
    (c : W →ₗ[ℂ] W) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.totalOp ρ σ (Forms.single Finset.univ fun _ => c)
      (S.totalOp ρ σ (Forms.single Finset.univ fun _ => c) m) = 0 := by
  have h : ∀ z, c ((S.ce ρ m + Forms.single Finset.univ fun z => c (m ∅ z) :
      Finset (Root n ℓ) → S.Point → W) ∅ z) = 0 := fun z => by
    rw [Pi.add_apply, Pi.add_apply, ce_empty,
      Forms.single_apply_ne Finset.univ_nonempty.ne_empty.symm]
    simp
  have h' := BorelSpace.ceOn_add (K := Finset.univ) hρ
    (BorelSpace.ceOn_mem_cochains (K := Finset.univ) hρ hm)
    (BorelSpace.single_mem_cochains Finset.univ (linearMap_comp_mem_regularMaps c (hm ∅)))
  rw [BorelSpace.ceOn_ceOn hρ hm, zero_add] at h'
  rw [BorelSpace.totalOp, BorelSpace.totalOp, act_single_univ, act_single_univ]
  simp only [h]
  exact (congrArg (· + _) (h'.trans (ce_single_univ ρ _))).trans
    ((zero_add _).trans (funext fun _ => ite_self _))

/-- The character of the product of all the odd generators of one copy. -/
def topChar : H₃ →* ℂˣ :=
  (MatrixFactorization.copyEntry Unit 0 0 * (MatrixFactorization.copyEntry Unit 0 2)⁻¹ *
    (MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd Unit _))) ^ 2

theorem isRegularChar_topChar : IsRegularChar topChar := by
  have h : (fun h : H₃ => (h.2.2.2 : ℂ)) ∈ equivGroupRing R 3 1 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  exact pow_mem (mul_mem (mul_mem (copyEntry_mem 0 0) (copyEntry_inv_mem 0 2)) h) 2

theorem roots_three : (Finset.univ : Finset (Root 3 1)) =
    {⟨0, 0, 1, by decide⟩, ⟨0, 0, 2, by decide⟩, ⟨0, 1, 2, by decide⟩} := by
  decide

theorem topChar_strongIncl (s : StrongGroup Unit 3 1) :
    (monomialWeight Unit (Finset.univ : Finset (Root 3 1)) s : ℂ) * s.2.2.2 *
      topChar (strongIncl Unit 3 1 s) = 1 := by
  rw [roots_three]
  simp [monomialWeight, rootWeight, topChar, copyEntry_strongIncl, Root.ext_iff,
    show (strongIncl Unit 3 1 s).2.2 = s.2.2 from rfl]
  field_simp

theorem isRationalRep_topRep : IsRationalRep R (charRep topChar 1) :=
  isRationalRep_charRep isRegularChar_topChar isRegularChar_one

/-- A split factorization with a correction in all three roots of one copy. -/
def topObject : EquivariantFactorization pointThree 0 where
  carrier := ℂ × ℂ
  rep := charRep topChar 1
  rational := isRationalRep_topRep
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  diff := Forms.single Finset.univ fun _ => LinearMap.inl ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ
  homogeneous :=
    { regular := fun T w => by
        by_cases hT : T = Finset.univ
        · subst hT
          exact const_mem_regularMaps ((w.2, 0) : ℂ × ℂ)
        · simp only [Forms.single_apply_ne hT]
          exact Submodule.zero_mem _
      parity := fun T z w => by
        by_cases hT : T = Finset.univ
        · subst hT
          have : (Finset.univ : Finset (Root 3 1)).card = 3 := by decide
          simp [this, Forms.single_apply_self]
          norm_num
        · simp [Forms.single_apply_ne hT]
      equivariant := fun s T z w => by
        by_cases hT : T = Finset.univ
        · subst hT
          have := topChar_strongIncl s
          simp [Forms.single_apply_self, ← mul_assoc, this]
        · rw [Forms.single_apply_ne hT]
          exact ((congrArg _ (map_zero _)).trans (smul_zero _)).symm }
  filtered := exists_filtration (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)) (by simp) (by simp)
    (fun T _ z w => by by_cases hT : T = Finset.univ <;> simp [Forms.single, hT])
    (fun T _ z w hw => by by_cases hT : T = Finset.univ <;> simp_all [Forms.single])
  total_total m hm :=
    have : Nonempty (Root 3 1) := ⟨⟨0, 0, 1, by decide⟩⟩
    (total_single_univ isRationalRep_topRep _ _ hm).trans
      (funext fun _ => funext fun _ => (zero_smul ℂ _).symm)
  diff_of_copy_ne _ _ h := absurd h not_exists_copy_ne

/-- A correction of a split factorization, graded or plain, may involve several roots of one
copy. -/
theorem split_several_roots (graded : Bool) :
    ∃ (X : EquivariantFactorization pointThree 0 graded) (T : Finset (Root 3 1)),
      (∃ a ∈ T, ∃ b ∈ T, a ≠ b) ∧ X.diff T ≠ 0 := by
  have h : topObject.diff Finset.univ ≠ 0 := fun h => by
    have h' : ((1, 0) : ℂ × ℂ) = 0 := LinearMap.congr_fun (congrFun h ()) ((0, 1) : ℂ × ℂ)
    simp at h'
  have h' : ∃ a ∈ (Finset.univ : Finset (Root 3 1)), ∃ b ∈ Finset.univ, a ≠ b := by decide
  cases graded with
  | true => exact ⟨topObject, _, h', h⟩
  | false => exact ⟨forget topObject, _, h', h⟩

end SeveralRoots

section Finite

open EquivariantFactorization Cardinal

attribute [local instance] lineAction

/-- The trivial representation of countable dimension on the line, without a differential. -/
def countableObject : EquivariantFactorization line 0 :=
  .ofStrict line 0 (1 : Representation ℂ LineGroup (ℕ →₀ ℂ)) (fun v => const_mem_regularMaps v)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) 0 (fun _ => Submodule.zero_mem _)
    (fun _ _ => neg_zero.symm) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp)
    fun _ _ => (zero_smul ℂ _).symm

/-- There is a factorization to which no factorization with a finite-dimensional representation is
isomorphic in the homotopy category. -/
theorem exists_not_finite : ∃ X : LargeHomotopyCategory line 0,
    ∀ Y : EquivariantHomotopyCategory line 0, IsEmpty (Y.obj ≅ X) := by
  refine ⟨classFunctor.obj countableObject, fun Y => ⟨fun e => ?_⟩⟩
  obtain ⟨f, hf⟩ := (classFunctor (S := line) (F := 0) (graded := true)).map_surjective
    (X := countableObject) (Y := Y.obj.as) e.inv
  obtain ⟨g, hg⟩ := (classFunctor (S := line) (F := 0) (graded := true)).map_surjective
    (X := Y.obj.as) (Y := countableObject) e.hom
  obtain ⟨k, -, h⟩ := (classFunctor_map_eq_iff (f ≫ g) (𝟙 countableObject)).1 (by
    rw [Functor.map_comp, hf, hg]
    exact e.inv_hom_id.trans (CategoryTheory.Functor.map_id _ _).symm)
  have hfg : ∀ w, g.field ∅ (0 : ℂ) (f.field ∅ (0 : ℂ) w) = w := fun w => by
    have h0 : ∀ m, countableObject.total m = 0 := fun m => funext fun T => funext fun z => by
      rw [EquivariantFactorization.total, BorelSpace.totalOp, line_ce, zero_add, line_act]
      rfl
    have := congrFun (congrFun (h _ (BorelSpace.single_mem_cochains ∅
      (const_mem_regularMaps (w : countableObject.carrier)))) ∅) (0 : ℂ)
    rw [h0, h0, BorelSpace.sub_act, Pi.sub_apply, Pi.sub_apply, line_act, line_act,
      comp_field_empty, Forms.single_apply_self, id_field, BorelSpace.idField,
      Forms.single_apply_self] at this
    exact sub_eq_zero.1 (this.trans (by simp))
  have : Module.Finite ℂ Y.obj.as.carrier := Y.property
  have : Module.Finite ℂ (ℕ →₀ ℂ) :=
    Module.Finite.of_injective (f.field ∅ (0 : ℂ)) (Function.LeftInverse.injective hfg)
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)))

/-- The Koszul factorization of `x y` has a finite-dimensional representation, and it is not zero in
the homotopy category. -/
theorem finite_exists : ∃ X : EquivariantHomotopyCategory space fun z => z.1 * z.2.1,
    X.obj = classFunctor.obj koszulXY ∧ Nontrivial (X ⟶ X) :=
  ⟨⟨classFunctor.obj koszulXY, inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))⟩, rfl, 𝟙 _,
    ObjectProperty.homMk (classFunctor.map (zeroHom koszulXY koszulXY)), fun h =>
      koszul_class_id_ne_zero (congrArg (fun f => f.hom) h).symm⟩

/-- The trivial representation with a basis `ι` on a point, without a differential. -/
def trivialObject (ι : Type) : EquivariantFactorization twoCopies 0 :=
  .ofStrict twoCopies 0 (1 : Representation ℂ H₂ (ι →₀ ℂ)) (fun v => const_mem_regularMaps v)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) 0 (fun _ => Submodule.zero_mem _)
    (fun _ _ => neg_zero.symm) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp)
    fun _ _ => (zero_smul ℂ _).symm

/-- On a point, a factorization with a finite-dimensional representation has at most as many
endomorphisms as there are complex numbers. -/
theorem mk_end_le (X : LargeHomotopyCategory twoCopies 0) [Module.Finite ℂ X.as.carrier] :
    #(X ⟶ X) ≤ 𝔠 := by
  obtain ⟨d, ⟨e⟩⟩ : ∃ d, Nonempty (twoCopies.Field X.as.carrier X.as.carrier ≃ (Fin d → ℂ)) :=
    ⟨_, ⟨(Module.finBasis ℂ (Finset (Root 2 2) → Unit → _ →ₗ[ℂ] _)).equivFun.toEquiv⟩⟩
  calc #(X ⟶ X) ≤ #(EquivariantFactorization.Hom X.as X.as) :=
        mk_le_of_surjective classFunctor.map_surjective
    _ ≤ #(twoCopies.Field X.as.carrier X.as.carrier) :=
        mk_le_of_injective (f := fun f => f.field) fun _ _ => EquivariantFactorization.Hom.ext
    _ = 𝔠 ^ d := by rw [mk_congr e]; simp
    _ ≤ 𝔠 := power_nat_le aleph0_le_continuum

/-- Factorizations of infinite dimension may have more endomorphisms: on a vector space with a basis
the projections to the subsets of the basis have different classes. -/
theorem mk_set_le_mk_end (ι : Type) : #(Set ι) ≤ #(classFunctor.obj (trivialObject ι) ⟶
    (classFunctor.obj (trivialObject ι) : LargeHomotopyCategory twoCopies 0)) := by
  classical
  let L (A : Set ι) : (ι →₀ ℂ) →ₗ[ℂ] ι →₀ ℂ :=
    Finsupp.lsum ℂ fun i => if i ∈ A then Finsupp.lsingle i else 0
  let f (A : Set ι) : trivialObject ι ⟶ trivialObject ι :=
    EquivariantFactorization.strictHom (fun _ hT => Forms.single_apply_ne hT _)
      (fun _ hT => Forms.single_apply_ne hT _) (fun _ => L A)
      (fun w => const_mem_regularMaps (L A w)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      fun _ _ => map_zero (L A)
  refine mk_le_of_injective (f := fun A => classFunctor.map (f A)) fun A B h => ?_
  obtain ⟨k, hk⟩ := homotopic_underlying ((classFunctor_map_eq_iff _ _).1 h) ()
  have h0 (w) : (trivialObject ι).diff ∅ () w = 0 := LinearMap.congr_fun (congrFun
    (Forms.single_apply_self (∅ : Finset (Root 2 2)) fun _ => (0 : (ι →₀ ℂ) →ₗ[ℂ] ι →₀ ℂ)) ()) w
  have hf (A : Set ι) (w) : (f A).field ∅ () w = L A w := LinearMap.congr_fun (congrFun
    (Forms.single_apply_self (∅ : Finset (Root 2 2)) fun _ => L A) ()) w
  have hAB (w) : (f A).field ∅ () w = (f B).field ∅ () w :=
    sub_eq_zero.1 ((hk w).trans (by rw [h0, h0, map_zero, add_zero]))
  have hL (w : ι →₀ ℂ) : L A w = L B w := (hf A w).symm.trans ((hAB w).trans (hf B w))
  ext i
  have h' := DFunLike.congr_fun (hL (Finsupp.single i 1)) i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [L, hA, hB] at h' ⊢

/-- On a point the factorizations with a finite-dimensional representation are fewer than all: the
two categories are not equivalent. -/
theorem isEmpty_finite_equivalence :
    IsEmpty (EquivariantHomotopyCategory twoCopies 0 ≌ LargeHomotopyCategory twoCopies 0) := by
  refine ⟨fun E => ?_⟩
  let X : LargeHomotopyCategory twoCopies 0 := classFunctor.obj (trivialObject ℂ)
  have := (E.inverse.obj X).property
  refine (cantor 𝔠).not_ge ?_
  calc 2 ^ 𝔠 = #(Set ℂ) := by rw [mk_set, mk_complex]
    _ ≤ #(X ⟶ X) := mk_set_le_mk_end ℂ
    _ = #(E.inverse.obj X ⟶ E.inverse.obj X) := mk_congr (E.fullyFaithfulInverse.homEquiv)
    _ ≤ #((E.inverse.obj X).obj ⟶ (E.inverse.obj X).obj) :=
      mk_le_of_injective (f := fun f => f.hom) fun _ _ h => ObjectProperty.hom_ext _ h
    _ ≤ 𝔠 := mk_end_le _

end Finite

end MatrixFactorization.CategorySanity

end
