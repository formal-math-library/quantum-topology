import Canon.MatrixFactorization.Equivariant.Group
import Canon.MatrixFactorization.Equivariant.Merge
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.OblomkovRozansky.FreeHilbert
import Canon.OblomkovRozansky.Generators

/-!
# The spaces behind the closure of a factorization

A factorization of the potential of `𝒳_2` is closed up along the locus where `g₁⁻¹ X g₁` is upper
triangular and `g₁⁻¹ g₂` lies in `B`.  After the action of `G` and of one copy of `B` this locus,
framed by a vector, is the space of `((X, Y, v), Y')`, with the diagonal `B` left to be divided out.
A point of `OblomkovRozansky.closureSpace n` has in addition an element `b` of `B`, on which the
group acts on the right: the functions on `B` turn a weakly equivariant factorization into a
strictly equivariant complex on the triples `(X, Y, v)`, through the left translations of `b`.

## Main definitions

* `OblomkovRozansky.restrictedSpace n`: the space of the points `((X, Y, v), Y')`.
* `OblomkovRozansky.closureRestriction n`: the map to `𝒳_2` sending a point to `(X, 1, Y', 1, Y)`.
* `OblomkovRozansky.closureSpace n`: the space of the points `(b, ((X, Y, v), Y'))`.
* `OblomkovRozansky.moved`: the triple `b • (X, Y, v)`, invariant under `B`.
* `OblomkovRozansky.closureCharacter`: the character of the dual of the unit by which the closure
  twists.
-/

noncomputable section

open Matrix MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

open FreeTriple (matrixPart pairFactor)

variable {n : ℕ}

/-! ### The restricted space -/

/-- A point `((X, Y, v), Y')`: a triple and one more strictly upper triangular matrix. -/
def RestrictedPoint (n : ℕ) : Type :=
  FreeTriple n × {A : Matrix (Fin n) (Fin n) ℂ // ∀ i j, j ≤ i → A i j = 0}

namespace RestrictedPoint

/-- The triple. -/
abbrev triple (z : RestrictedPoint n) : FreeTriple n :=
  z.1

/-- The strictly upper triangular matrix of the first copy. -/
abbrev Y' (z : RestrictedPoint n) : Matrix (Fin n) (Fin n) ℂ :=
  z.2.1

theorem Y'_strict (z : RestrictedPoint n) : ∀ i j, j ≤ i → z.Y' i j = 0 :=
  z.2.2

@[ext]
theorem ext {z w : RestrictedPoint n} (h₁ : z.triple = w.triple) (h₂ : z.Y' = w.Y') : z = w :=
  Prod.ext h₁ (Subtype.ext h₂)

end RestrictedPoint

/-- The action `(c, λ, μ) • (p, Y') = ((c, λ, μ) • p, λ² μ² c Y' c⁻¹)`. -/
instance : SMul (EquivGroup Unit n 1) (RestrictedPoint n) where
  smul h z :=
    (h • z.triple,
      ⟨pairFactor h 1 • ((matrixPart h).val * z.Y' * ((matrixPart h)⁻¹).val), fun i j hij => by
        rw [Matrix.smul_apply, conj_strict (h.2.1 0) z.Y'_strict i j hij, smul_zero]⟩)

theorem smul_triple (h : EquivGroup Unit n 1) (z : RestrictedPoint n) :
    (h • z).triple = h • z.triple :=
  rfl

theorem smul_Y' (h : EquivGroup Unit n 1) (z : RestrictedPoint n) :
    (h • z).Y' = pairFactor h 1 • ((matrixPart h).val * z.Y' * ((matrixPart h)⁻¹).val) :=
  rfl

instance : MulAction (EquivGroup Unit n 1) (RestrictedPoint n) where
  one_smul z := by
    refine RestrictedPoint.ext ?_ ?_ <;> simp [smul_triple, smul_Y', pairFactor, matrixPart]
  mul_smul g h z := by
    refine RestrictedPoint.ext (mul_smul g h z.triple) ?_
    simp only [smul_Y', matrixPart, pairFactor, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply,
      Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc, mul_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    ring

/-- The regular functions: those of the triple and the polynomials in the entries of `Y'`. -/
def restrictedRing (n : ℕ) : Subalgebra ℂ (RestrictedPoint n → ℂ) :=
  Algebra.adjoin ℂ
    ((fun a z => a z.triple) '' (FreeTriple.functions n : Set (FreeTriple n → ℂ)) ∪
      Set.range (fun p : Fin n × Fin n => fun z => z.Y' p.1 p.2))

theorem triple_mem_restrictedRing {a : FreeTriple n → ℂ} (ha : a ∈ FreeTriple.functions n) :
    (fun z : RestrictedPoint n => a z.triple) ∈ restrictedRing n :=
  Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem Y'_mem_restrictedRing (i j : Fin n) :
    (fun z : RestrictedPoint n => z.Y' i j) ∈ restrictedRing n :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

theorem matrixPart_mem (i j : Fin n) :
    (fun h : EquivGroup Unit n 1 => (matrixPart h).val i j) ∈ equivGroupRing unitFunctions n 1 :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))

theorem pairFactor_one_mem :
    (fun h : EquivGroup Unit n 1 => pairFactor h 1) ∈ equivGroupRing unitFunctions n 1 := by
  have hl : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)) ∈ equivGroupRing unitFunctions n 1 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)) ∈ equivGroupRing unitFunctions n 1 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  simpa [pairFactor, Pi.mul_def, Pi.pow_def] using mul_mem (pow_mem hl 2) (pow_mem hm 2)

/-- The points `((X, Y, v), Y')` are an affine variety. -/
theorem isCoordinateRing_restrictedRing : IsCoordinateRing (restrictedRing n) := by
  have h := FreeTriple.isCoordinateRing_functions (n := n)
  rw [← Algebra.adjoin_eq (FreeTriple.functions n)] at h
  have h' := h.prod_adjoin (isCoordinateRing_entries fun i j : Fin n => j ≤ i)
  rw [← Set.range_comp] at h'
  exact h'

theorem restrictedRing_smul {a : RestrictedPoint n → ℂ} (ha : a ∈ restrictedRing n) :
    (fun q : EquivGroup Unit n 1 × RestrictedPoint n => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions n 1) (restrictedRing n) := by
  set P := prodRing (equivGroupRing unitFunctions n 1) (restrictedRing n)
  have hc : ∀ i j, (fun q : EquivGroup Unit n 1 × RestrictedPoint n =>
      (matrixPart q.1).val i j) ∈ P := fun i j => fst_mem_prodRing (matrixPart_mem i j)
  have hc' : ∀ i j, (fun q : EquivGroup Unit n 1 × RestrictedPoint n =>
      ((matrixPart q.1)⁻¹).val i j) ∈ P := fun i j =>
    fst_mem_prodRing (inv_matrixPart_mem i j)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨p, rfl⟩
    · suffices ∀ g ∈ prodRing (equivGroupRing unitFunctions n 1) (FreeTriple.functions n),
          (fun q : EquivGroup Unit n 1 × RestrictedPoint n => g (q.1, q.2.triple)) ∈ P from
        this _ (regular_smul_freeTriple hf)
      intro g hg
      induction hg using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact fst_mem_prodRing hc
        · exact snd_mem_prodRing (triple_mem_restrictedRing hc)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · convert mul_mem (fst_mem_prodRing pairFactor_one_mem) (matrixMul_mem
        (matrixMul_mem hc fun i j => snd_mem_prodRing (Y'_mem_restrictedRing i j)) hc' p.1 p.2)
        using 1
      funext q
      simp [smul_Y']
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The space of the points `((X, Y, v), Y')`. -/
abbrev restrictedSpace (n : ℕ) : BorelSpace Unit unitFunctions n 1 where
  Point := RestrictedPoint n
  ring := restrictedRing n
  variety := isCoordinateRing_restrictedRing
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ => restrictedRing_smul

/-! ### The map to `𝒳_2` -/

/-- The point `(X, 1, Y', 1, Y)` of `𝒳_2`. -/
def closurePoint (z : RestrictedPoint n) : ConfigPoint n 2 where
  X := z.triple.X
  g := 1
  Y := ![z.Y', z.triple.Y]
  Y_strict k i j h := by
    fin_cases k
    · exact z.Y'_strict i j h
    · exact z.triple.strictlyUpper h

/-- The diagonal embedding of `B × T_sc` in `G × B² × T_sc`. -/
def closureHom (n : ℕ) : EquivGroup Unit n 1 →* EquivGroup (GL (Fin n) ℂ) n 2 where
  toFun h := (matrixPart h, fun _ => h.2.1 0, h.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal matrix in `G` of an element of the torus. -/
def torusMatrix (n : ℕ) : (Fin n → ℂˣ) →* GL (Fin n) ℂ :=
  (borelSubgroup n).subtype.comp borelDiag

/-- The diagonal embedding of `T × T_sc` in `G × T² × T_sc`. -/
def closureStrong (n : ℕ) : StrongGroup Unit n 1 →* StrongGroup (GL (Fin n) ℂ) n 2 where
  toFun s := (torusMatrix n (s.2.1 0), fun _ => s.2.1 0, s.2.2)
  map_one' := Prod.ext (map_one (torusMatrix n)) rfl
  map_mul' s t := Prod.ext (map_mul (torusMatrix n) (s.2.1 0) (t.2.1 0)) rfl

theorem closureHom_strongIncl (s : StrongGroup Unit n 1) :
    closureHom n (strongIncl Unit n 1 s) =
      strongIncl (GL (Fin n) ℂ) n 2 (closureStrong n s) :=
  rfl

theorem closurePoint_smul (h : EquivGroup Unit n 1) (z : RestrictedPoint n) :
    closurePoint (h • z) = closureHom n h • closurePoint z := by
  refine ConfigPoint.ext ?_ ?_ ?_
  · show (h • z.triple).X = _
    simp [smul_X, closureHom, closurePoint, FreeTriple.pair, conj, pairFactor,
      show (h • z.triple).X = pairFactor h 0 • conj (matrixPart h) z.triple.pair 0 from rfl]
  · funext k
    show (1 : GL (Fin n) ℂ) = matrixPart h * 1 * (h.2.1 0 : GL (Fin n) ℂ)⁻¹
    simp [matrixPart]
  · funext k
    fin_cases k
    · show (h • z).Y' = _
      simp [smul_Y', smul_Y, closureHom, closurePoint, pairFactor, matrixPart]
    · show (h • z.triple).Y = _
      simp [smul_Y, closureHom, closurePoint, FreeTriple.pair, conj, pairFactor, matrixPart,
        show (h • z.triple).Y = pairFactor h 1 • conj (matrixPart h) z.triple.pair 1 from rfl]

theorem comp_closurePoint_mem {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (closurePoint z)) ∈ restrictedRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
    · exact triple_mem_restrictedRing (FreeTriple.entry 0 p.1 p.2).2
    · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val p.2.1 p.2.2)
    · exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
    · fin_cases k
      · exact Y'_mem_restrictedRing i j
      · exact triple_mem_restrictedRing (FreeTriple.entry 1 i j).2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The map `((X, Y, v), Y') ↦ (X, 1, Y', 1, Y)` of the spaces. -/
abbrev closureRestriction (n : ℕ) : (restrictedSpace n).Point → (configurationSpace n 2).Point :=
  closurePoint

/-- The potential vanishes on the image. -/
theorem potential_closurePoint (z : RestrictedPoint n) : potential n (closurePoint z) = 0 := by
  have h : ∀ i j, z.triple.X i j * (z.Y' - z.triple.Y) j i = 0 := fun i j => by
    rcases lt_or_ge j i with hji | hij
    · simp [z.triple.upper hji]
    · simp [z.Y'_strict j i hij, z.triple.strictlyUpper hij]
  simpa [potential, closurePoint, Matrix.trace, Matrix.mul_apply] using
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => h i j

theorem closureHom_rootSubgroup (a : Root n 1) (t : ℂ) :
    closureHom n (rootSubgroup a t) =
      BorelSpace.groupIncl (borelTransvection a.row a.col a.row_lt_col t : GL (Fin n) ℂ) *
        (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t) := by
  have hc : a.copy = 0 := Subsingleton.elim _ _
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [closureHom, rootSubgroup, matrixPart, hc]
  · fin_cases k <;> simp [closureHom, rootSubgroup, hc]
  · simp [closureHom, rootSubgroup]

theorem rootWeight_closureStrong (a : Root n 1) (k : Fin 2) (s : StrongGroup Unit n 1) :
    rootWeight (GL (Fin n) ℂ) (a.moveTo k : Root n 2) (closureStrong n s) =
      rootWeight Unit a s := by
  have hc : a.copy = 0 := Subsingleton.elim _ _
  simp [rootWeight, closureStrong, hc]

theorem monomialWeight_splitRoots {A T : Finset (Root n 1)} (h : A ⊆ T)
    (s : StrongGroup Unit n 1) :
    monomialWeight (GL (Fin n) ℂ) (splitRoots A T) (closureStrong n s) =
      monomialWeight Unit T s := by
  rw [splitRoots, monomialWeight_union (disjoint_images _ _)]
  simp only [monomialWeight, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    Finset.prod_image ((Root.moveTo_strictMono _).injective.injOn), rootWeight_closureStrong]
  rw [mul_comm]
  exact Finset.prod_sdiff h

/-- A constant is the value, on the image, of a map fixed by `G`. -/
theorem exists_lift_closurePoint {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ f ∈ regularMaps (configurationSpace n 2).ring W,
      (∀ g, (configurationSpace n 2).mapRep ρ (BorelSpace.groupIncl g) f = f) ∧
        ∀ z, f (closurePoint z) = w := by
  refine ⟨fun x : ConfigPoint n 2 => ρ (BorelSpace.groupIncl (x.g 0)) w,
    comp_mem_regularMaps (fun x : ConfigPoint n 2 => BorelSpace.groupIncl (n := n) (x.g 0))
      (fun a ha => ?_) (hρ w), fun g => funext fun x => ?_, fun z => ?_⟩
  · show (fun x : ConfigPoint n 2 => a (BorelSpace.groupIncl (x.g 0))) ∈ configRing n 2
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
      · induction hc using Algebra.adjoin_induction with
        | mem u hu =>
          rcases hu with ⟨p, rfl⟩ | rfl
          · exact g_mem_configRing 0 p.1 p.2
          · exact detInv_mem_configRing 0
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact add_mem hx hy
        | mul x y _ _ hx hy => exact mul_mem hx hy
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
      · rcases hy with rfl | rfl | rfl | rfl <;>
          simp [← Pi.one_def]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · show ρ (BorelSpace.groupIncl g)
      (ρ (BorelSpace.groupIncl (((BorelSpace.groupIncl g)⁻¹ • x : ConfigPoint n 2).g 0)) w) =
        ρ (BorelSpace.groupIncl (x.g 0)) w
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    refine Prod.ext ?_ (Prod.ext (funext fun _ => ?_) ?_)
    · show g * (g⁻¹ * x.g 0 * (1 : GL (Fin n) ℂ)⁻¹) = x.g 0
      simp
    all_goals simp [BorelSpace.groupIncl]
  · show ρ (BorelSpace.groupIncl (1 : GL (Fin n) ℂ)) w = w
    rw [show BorelSpace.groupIncl (n := n) (1 : GL (Fin n) ℂ) = 1 from rfl, map_one]
    rfl

/-! ### The space with the element of the Borel subgroup -/

/-- A point `(b, ((X, Y, v), Y'))`. -/
def ClosurePoint (n : ℕ) : Type :=
  borelSubgroup n × RestrictedPoint n

namespace ClosurePoint

/-- The element of the Borel subgroup. -/
abbrev b (z : ClosurePoint n) : borelSubgroup n :=
  z.1

/-- The restricted point. -/
abbrev point (z : ClosurePoint n) : RestrictedPoint n :=
  z.2

@[ext]
theorem ext {z w : ClosurePoint n} (h₁ : z.b = w.b) (h₂ : z.point = w.point) : z = w :=
  Prod.ext h₁ h₂

end ClosurePoint

/-- The action `(c, λ, μ) • (b, z) = (b c⁻¹, (c, λ, μ) • z)`. -/
instance : SMul (EquivGroup Unit n 1) (ClosurePoint n) where
  smul h z := (z.b * (h.2.1 0)⁻¹, h • z.point)

theorem smul_b (h : EquivGroup Unit n 1) (z : ClosurePoint n) :
    (h • z).b = z.b * (h.2.1 0)⁻¹ :=
  rfl

instance : MulAction (EquivGroup Unit n 1) (ClosurePoint n) where
  one_smul z := ClosurePoint.ext (by simp [smul_b]) (one_smul _ z.point)
  mul_smul g h z := ClosurePoint.ext (by simp [smul_b, mul_assoc]) (mul_smul g h z.point)

/-- The regular functions: the polynomials in the entries of `b` and the inverses of its diagonal
entries, with the regular functions of the restricted point. -/
def closureRing (n : ℕ) : Subalgebra ℂ (ClosurePoint n → ℂ) :=
  Algebra.adjoin ℂ
    (Set.range (fun p : Fin n × Fin n => fun z => (z.b : GL (Fin n) ℂ).val p.1 p.2) ∪
      Set.range (fun i : Fin n => fun z => ((z.b : GL (Fin n) ℂ).val i i)⁻¹) ∪
      (fun a z => a z.point) '' (restrictedRing n : Set (RestrictedPoint n → ℂ)))

theorem b_mem_closureRing (i j : Fin n) :
    (fun z : ClosurePoint n => (z.b : GL (Fin n) ℂ).val i j) ∈ closureRing n :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨(i, j), rfl⟩))

theorem bInv_mem_closureRing (i : Fin n) :
    (fun z : ClosurePoint n => ((z.b : GL (Fin n) ℂ).val i i)⁻¹) ∈ closureRing n :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem point_mem_closureRing {a : RestrictedPoint n → ℂ} (ha : a ∈ restrictedRing n) :
    (fun z : ClosurePoint n => a z.point) ∈ closureRing n :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

/-- The points `(b, ((X, Y, v), Y'))` are an affine variety. -/
theorem isCoordinateRing_closureRing : IsCoordinateRing (closureRing n) := by
  have h := isCoordinateRing_restrictedRing (n := n)
  rw [← Algebra.adjoin_eq (restrictedRing n)] at h
  have h' := (isCoordinateRing_borel (n := n)).prod_adjoin h
  rw [Set.image_union, ← Set.range_comp, ← Set.range_comp] at h'
  exact h'

theorem closureRing_smul {a : ClosurePoint n → ℂ} (ha : a ∈ closureRing n) :
    (fun q : EquivGroup Unit n 1 × ClosurePoint n => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions n 1) (closureRing n) := by
  set P := prodRing (equivGroupRing unitFunctions n 1) (closureRing n)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩
    · exact matrixMul_mem (fun i j => snd_mem_prodRing (b_mem_closureRing i j))
        (fun i j => fst_mem_prodRing (inv_matrixPart_mem i j)) p.1 p.2
    · convert mul_mem (snd_mem_prodRing (bInv_mem_closureRing i))
        (fst_mem_prodRing (matrixPart_mem i i)) using 1
      funext q
      show (((q.2.b * (q.1.2.1 0)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val i i)⁻¹ = _
      rw [borel_diag_mul, mul_inv]
      congr 1
      exact inv_eq_of_mul_eq_one_left (borel_diag_mul_inv (q.1.2.1 0) i)
    · suffices ∀ g ∈ prodRing (equivGroupRing unitFunctions n 1) (restrictedRing n),
          (fun q : EquivGroup Unit n 1 × ClosurePoint n => g (q.1, q.2.point)) ∈ P from
        this _ (restrictedRing_smul hf)
      intro g hg
      induction hg using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact fst_mem_prodRing hc
        · exact snd_mem_prodRing (point_mem_closureRing hc)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The space of the points `(b, ((X, Y, v), Y'))`. -/
abbrev closureSpace (n : ℕ) : BorelSpace Unit unitFunctions n 1 where
  Point := ClosurePoint n
  ring := closureRing n
  variety := isCoordinateRing_closureRing
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ => closureRing_smul

/-- The projection that forgets `b`. -/
def forgetElement (n : ℕ) : BorelSpace.Morphism (closureSpace n) (restrictedSpace n) where
  toFun := ClosurePoint.point
  copies := RelEmbedding.refl _
  regular := fun _ => point_mem_closureRing
  map_smul _ _ := rfl

/-! ### The moved triple -/

/-- The element `b` of a point, in the group. -/
def pointElement (z : ClosurePoint n) : EquivGroup Unit n 1 :=
  ((), fun _ => z.b, 1)

/-- The triple `b • (X, Y, v)`, unchanged by `B` acting on the right of `b`. -/
def moved (z : ClosurePoint n) : FreeTriple n :=
  pointElement z • z.point.triple

theorem moved_mem {a : FreeTriple n → ℂ} (ha : a ∈ FreeTriple.functions n) :
    (fun z => a (moved z)) ∈ closureRing n := by
  suffices ∀ f ∈ prodRing (equivGroupRing unitFunctions n 1) (FreeTriple.functions n),
      (fun z : ClosurePoint n => f (pointElement z, z.point.triple)) ∈ closureRing n from
    this _ (regular_smul_freeTriple ha)
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · induction hc using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ((⟨f, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hu
        · exact Subalgebra.algebraMap_mem _ (f ())
        · exact b_mem_closureRing p.2.1 p.2.2
        · exact bInv_mem_closureRing p.2
        · rcases hu with rfl | rfl | rfl | rfl <;>
            simp [pointElement, ← Pi.one_def]
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact point_mem_closureRing (triple_mem_restrictedRing hc)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The part of an element in `T_sc`. -/
def scalingPart (n : ℕ) : EquivGroup Unit n 1 →* EquivGroup Unit n 1 where
  toFun h := ((), 1, h.2.2)
  map_one' := rfl
  map_mul' _ _ := by simp

/-- `B` leaves the moved triple in place, and `T_sc` moves it. -/
theorem moved_smul (h : EquivGroup Unit n 1) (z : ClosurePoint n) :
    moved (h • z) = scalingPart n h • moved z := by
  show pointElement (h • z) • h • z.point.triple = scalingPart n h • pointElement z • z.point.triple
  rw [← mul_smul, ← mul_smul]
  congr 1
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [pointElement, scalingPart, smul_b]
  · simp [pointElement, scalingPart]

/-- The left translation of `b`. -/
def leftTranslate (c : borelSubgroup n) (z : (closureSpace n).Point) : (closureSpace n).Point :=
  (c * z.b, z.point)

theorem leftTranslate_smul (c : borelSubgroup n) (h : EquivGroup Unit n 1)
    (z : (closureSpace n).Point) : leftTranslate c (h • z) = h • leftTranslate c z :=
  ClosurePoint.ext (mul_assoc c z.b _).symm rfl

theorem moved_leftTranslate (c : borelSubgroup n) (z : (closureSpace n).Point) :
    moved (leftTranslate c z) = (((), fun _ => c, 1) : EquivGroup Unit n 1) • moved z := by
  show pointElement (leftTranslate c z) • z.point.triple =
    _ • pointElement z • z.point.triple
  rw [← mul_smul]
  congr 1
  exact Prod.ext rfl (Prod.ext rfl (one_mul _).symm)

/-! ### The twist -/

/-- A diagonal entry, as a character of the Borel subgroup. -/
def borelEntry (k : Fin n) : borelSubgroup n →* ℂˣ where
  toFun b := Units.mk0 ((b : GL (Fin n) ℂ).val k k)
    (left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b k))
  map_one' := Units.ext (by simp)
  map_mul' b c := Units.ext (borel_diag_mul b c k)

/-- The character of the degree zero generator of the unit, on the diagonal copy of the Borel
subgroup and `T_sc`: the twist of the closure. -/
def closureCharacter (n : ℕ) : EquivGroup Unit n 1 →* ℂˣ where
  toFun h := (∏ a : Root n 1, borelEntry a.col (h.2.1 0) * (borelEntry a.row (h.2.1 0))⁻¹) *
    (h.2.2.1⁻¹ ^ (2 * lowerCount n) * h.2.2.2⁻¹ ^ lowerCount n)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, mul_inv, mul_pow,
      Finset.prod_mul_distrib]
    ac_rfl

theorem closureCharacter_rootSubgroup (a : Root n 1) (t : ℂ) :
    closureCharacter n (rootSubgroup a t) = 1 := by
  have hd : ∀ k, borelEntry k ((rootSubgroup (G := Unit) a t).2.1 0) = 1 := fun k => by
    refine Units.ext ?_
    have hne : ¬(a.row = k ∧ a.col = k) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
    have hc : a.copy = 0 := Subsingleton.elim _ _
    simp [borelEntry, rootSubgroup, hc, transvection, hne]
  show (∏ b : Root n 1, borelEntry b.col _ * (borelEntry b.row _)⁻¹) * _ = 1
  simp only [hd]
  simp [rootSubgroup]

/-- On the torus the twist is the degree zero character of the unit. -/
theorem closureCharacter_strongIncl (s : StrongGroup Unit n 1) :
    closureCharacter n (strongIncl Unit n 1 s) = unitBottom (closureStrong n s) := by
  have hd : ∀ k, borelEntry k (borelDiag (s.2.1 0)) = s.2.1 0 k := fun k =>
    Units.ext (Matrix.diagonal_apply_eq _ _)
  show (∏ a : Root n 1, borelEntry a.col (borelDiag (s.2.1 0)) *
    (borelEntry a.row (borelDiag (s.2.1 0)))⁻¹) * _ = _
  simp only [hd]
  rfl

theorem closureCharacter_mem :
    (fun h : EquivGroup Unit n 1 => (closureCharacter n h : ℂ)) ∈
      equivGroupRing unitFunctions n 1 := by
  set E := equivGroupRing unitFunctions n 1
  have hprod : (fun h : EquivGroup Unit n 1 =>
      ∏ a : Root n 1, (matrixPart h).val a.col a.col * ((matrixPart h).val a.row a.row)⁻¹) ∈ E := by
    convert Subalgebra.prod_mem E (t := Finset.univ) fun (a : Root n 1) _ =>
      mul_mem (matrixPart_mem a.col a.col)
        (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, a.row), rfl⟩))) using 1
    funext h
    simp [Finset.prod_apply]
  have hl : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  convert mul_mem hprod (mul_mem (pow_mem hl (2 * lowerCount n)) (pow_mem hm (lowerCount n)))
    using 1
  funext h
  simp [closureCharacter, borelEntry, matrixPart]

end OblomkovRozansky
