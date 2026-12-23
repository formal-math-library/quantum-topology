import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Classes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CommonZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.LineSumMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LineSumClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedPolynomials

/-!
# Classes on the zeros of coordinates

The polynomials in the Chern classes of a family of characters act on the classes of a sheaf. If the
Chern classes act injectively, then the multiples of their product are the classes of the inverse
image of the sheaf on the sum of the line bundles that come from the common zeros of the
coordinates.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.eval`: the action of polynomials in Chern classes.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.comap_noCommonZero`: the classes on the common zeros.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {P Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  (c : ChernClasses.{w} k F ℓ) {ι κ : Type}

theorem Classes.bijective_pull [Finite ι] {φ : Map S T} (h : φ.IsAffineBundle ι)
    (Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective (Classes.pull @h.isSmooth Y) := by
  have key (b : ℤ) (n : ℕ) := bijective_extMap @h.isSmooth (.refl _)
    (bijective_mapExtAddHom_constantSheaf h Y ∅) b n
  refine ⟨fun x y hxy ↦ funext fun b ↦ funext fun n ↦ (key b n).1 ?_, fun z ↦ ?_⟩
  · exact congrFun (congrFun hxy b) n
  · choose x hx using fun b n ↦ (key b n).2 (z b n)
    exact ⟨x, funext fun b ↦ funext (hx b)⟩

namespace ChernClasses

section Eval

variable (χ : ι → Character S)

/-- The action of polynomials in the Chern classes of characters. -/
def eval : MvPolynomial ι ℤ_[ℓ] →ₐ[ℤ_[ℓ]] Module.End ℤ_[ℓ] (Classes P) :=
  (exists_algHom_of_commute fun i j ↦ c.commute_mul (χ i) (χ j)).choose

theorem eval_X (i : ι) : c.eval χ (P := P) (X i) = c.mul (χ i) :=
  (exists_algHom_of_commute fun i j ↦ c.commute_mul (χ i) (χ j)).choose_spec i

theorem eval_rename (e : κ → ι) (p : MvPolynomial κ ℤ_[ℓ]) :
    c.eval χ (P := P) (.rename e p) = c.eval (χ ∘ e) p := by
  suffices (c.eval χ).comp (MvPolynomial.rename e) = c.eval (χ ∘ e) (P := P) from congr($this p)
  ext i : 1
  simp [eval_X]

theorem comap_eval (f : P ⟶ Q) (p : MvPolynomial ι ℤ_[ℓ]) (x : Classes Q) :
    Classes.comap f (c.eval χ p x) = c.eval χ p (Classes.comap f x) := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp => rw [map_mul, Module.End.mul_apply, hp, eval_X, c.comap_mul, map_mul, eval_X,
      Module.End.mul_apply]

theorem pull_eval {φ : Map S T} (hφ : φ.IsSmooth) {χ : ι → Character S} {χ' : ι → Character T}
    (h : ∀ i (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (χ' i).value A (φ.onGroup A g) = (χ i).value A g)
    {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (p : MvPolynomial ι ℤ_[ℓ])
    (x : Classes Y) :
    Classes.pull @hφ Y (c.eval χ' p x) = c.eval χ p (Classes.pull @hφ Y x) := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp => rw [map_mul, Module.End.mul_apply, hp, eval_X, c.pull_mul @hφ (h i), map_mul,
      eval_X, Module.End.mul_apply]

end Eval

omit [IsAlgClosed F] in
theorem zero_mem_multiples {n : ℕ} (χ : Fin n → Character S) (b : ℤ) (m : ℕ) :
    0 ∈ c.multiples P χ b m := by
  cases n with
  | zero => trivial
  | succ n => exact .inl rfl

/-- The multiples of a product of Chern classes. -/
theorem forall_mem_multiples_iff {n : ℕ} (χ : Fin n → Character S) (x : Classes P) :
    (∀ b m, x b m ∈ c.multiples P χ b m) ↔ ∃ y, c.eval χ (∏ i, X i) y = x := by
  induction n generalizing x with
  | zero => exact iff_of_true (fun _ _ ↦ trivial) ⟨x, by simp⟩
  | succ n ih =>
    have h (y : Classes P) : c.eval χ (∏ i, X i) y =
        c.mul (χ (Fin.last n)) (c.eval (χ ∘ Fin.castSucc) (∏ i, X i) y) := by
      rw [Fin.prod_univ_castSucc, mul_comm, map_mul, Module.End.mul_apply, eval_X, ← eval_rename,
        map_prod (MvPolynomial.rename (R := ℤ_[ℓ]) Fin.castSucc)]
      simp only [MvPolynomial.rename_X]
    simp_rw [h]
    constructor
    · intro hx
      have key (b : ℤ) (m : ℕ) : ∃ y ∈ c.multiples P (χ ∘ Fin.castSucc) b m,
          y.comp (c.chern (χ (Fin.last n)) rfl) rfl = x (b + 1) (m + 2) := by
        obtain h | ⟨b', m', hb, hm, y, hy, hy'⟩ := hx (b + 1) (m + 2)
        · exact ⟨0, c.zero_mem_multiples _ _ _, by rw [Ext.zero_comp, h]⟩
        · obtain rfl := add_right_cancel hb
          obtain rfl := add_right_cancel hm
          exact ⟨y, hy, hy'⟩
      choose y hy hy' using key
      obtain ⟨z, rfl⟩ := (ih (χ ∘ Fin.castSucc) y).1 hy
      refine ⟨z, (c.eq_mul (fun b m hm ↦ ?_) fun {b b'} hb m ↦ ?_).symm⟩
      · obtain h | ⟨b', m', hb, hm', -⟩ := hx b m
        · exact h
        · omega
      · subst hb
        exact (hy' b m).symm
    · rintro ⟨z, rfl⟩ b m
      obtain hm | hm := lt_or_ge m 2
      · exact .inl (c.mul_apply_of_lt _ hm _)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
        exact .inr ⟨b - 1, m, Int.sub_add_cancel b 1, rfl, _,
          (ih (χ ∘ Fin.castSucc) _).2 ⟨z, rfl⟩ _ _, (c.mul_apply _ _ _ _).symm⟩

end ChernClasses

section Zeros

open lineSum

variable {χ : ι → Character S} {I : Finset ι}

omit [IsAlgClosed F] in
theorem lineSum.nonzeroCharts_chartMap_iff {n : ℕ} {e : Fin n → ι} (h : Set.range e = I)
    (hρ : (restrict χ e).IsSmooth) (q : Chart (lineSum χ) F) :
    nonzeroCharts F (χ ∘ e) ((chartMap hρ).obj q) ↔ noCommonZero F (coordinate χ) I q := by
  let v : ι → q.ring := (q.point : S.Points q.ring × (ι → q.ring)).2
  have h' : (fun i ↦ (coordinate χ i).value q.point) '' I = Set.range (v ∘ e) := by
    rw [← h, Set.range_comp]
    rfl
  refine Iff.trans ?_ (iff_of_eq (congrArg (Ideal.span · = ⊤) h'.symm))
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  rfl

variable [Finite ι] {π : Map (lineSum χ) S} (hπ : π.IsSmooth)
  {Z : Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ])}
  {s : (inverseImage hπ ℤ_[ℓ]).obj P ⟶ Z}

/-- If the products with some Chern classes are injective, then the classes of a sheaf on the zeros
of the coordinates are the multiples of their product. -/
theorem lineSum.comap_noCommonZero (h : π = projection χ)
    (hχ : ∀ i ∈ I, Function.Injective (c.mul (χ i) (P := P)))
    (hs : IsOpenQuotient (noCommonZero_of_hom (t := coordinate χ) (I := I)) s) :
    Function.Injective (Classes.comap s) ∧ ∀ x : Classes P,
      (∃ z, Classes.comap s z = Classes.pull @hπ P x) ↔ ∃ y, c.eval χ (∏ i ∈ I, X i) y = x := by
  let e : Fin I.card → ι := Subtype.val ∘ I.equivFin.symm
  have he : Function.Injective e := Subtype.val_injective.comp I.equivFin.symm.injective
  have he' : Set.range e = I := (I.equivFin.symm.surjective.range_comp _).trans Subtype.range_coe
  have hρ := isAffineBundle_restrict_of_injective χ he
  have hπ' := isAffineBundle_projection (χ ∘ e)
  obtain ⟨Z', t, ht, h'⟩ := exists_thomQuotient c P (χ ∘ e)
    (fun i {_ _} hb {_} ↦ c.eq_zero_of_injective_mul _ (hχ _ (I.equivFin.symm i).2) hb rfl)
    @hπ'.isSmooth rfl
  let U := inverseImage (F := F) hρ.isSmooth ℤ_[ℓ]
  let α := (Classes.compIso F ℓ @hρ.isSmooth @hπ'.isSmooth @hπ h.symm).app P
  obtain ⟨β, hβ⟩ := hs.exists_iso (t := α.inv ≫ U.map t)
    ((IsOpenQuotient.iso_comp α.inv (ht.inverseImage @hρ.isSmooth)).congr fun q ↦
      nonzeroCharts_chartMap_iff he' @hρ.isSmooth q)
  have hα := (Classes.bijective_comap α.inv).injective.comp (Classes.bijective_pull hρ _).injective
  have h₁ (z : Classes Z') :
      Classes.comap s (Classes.comap β.hom (Classes.pull @hρ.isSmooth Z' z)) =
        Classes.comap α.inv (Classes.pull @hρ.isSmooth _ (Classes.comap t z)) := by
    rw [Classes.comap_comap, hβ, ← Classes.comap_comap, ← Classes.pull_comap]
  have h₂ (x : Classes P) : Classes.pull @hπ P x =
      Classes.comap α.inv (Classes.pull @hρ.isSmooth _ (Classes.pull @hπ'.isSmooth P x)) := by
    rw [Classes.pull_pull @hρ.isSmooth @hπ'.isSmooth @hπ h.symm, Classes.comap_comap]
    exact ((congrArg (Classes.comap · (Classes.pull @hπ P x)) α.inv_hom_id).trans
      (Classes.comap_id _)).symm
  have hb := (Classes.bijective_comap β.hom).comp (Classes.bijective_pull hρ Z')
  have ht' : Function.Injective (Classes.comap t) := fun x y hxy ↦
    funext fun b ↦ funext fun m ↦ (h' b m).1 (congrFun (congrFun hxy b) m)
  constructor
  · exact (Function.Injective.of_comp_iff' _ hb).1 fun x y hxy ↦
      ht' (hα (((h₁ x).symm.trans hxy).trans (h₁ y)))
  · intro x
    have hI : c.eval χ (P := P) (∏ i ∈ I, X i) = c.eval (χ ∘ e) (∏ i, X i) := by
      rw [← c.eval_rename, map_prod (MvPolynomial.rename (R := ℤ_[ℓ]) e)]
      simp only [MvPolynomial.rename_X]
      rw [← Finset.prod_coe_sort I, ← I.equivFin.symm.prod_comp]
      rfl
    rw [hI, ← c.forall_mem_multiples_iff, hb.2.exists]
    refine (exists_congr fun z ↦ ?_ : _ ↔ ∃ z, Classes.comap t z =
      Classes.pull @hπ'.isSmooth P x).trans ⟨fun ⟨z, hz⟩ b m ↦ ?_, fun h ↦ ?_⟩
    · rw [Function.comp_apply, h₁, h₂]
      exact hα.eq_iff
    · exact ((h' b m).2 _).1 ⟨z b m, congrFun (congrFun hz b) m⟩
    · choose z hz using fun b m ↦ ((h' b m).2 _).2 (h b m)
      exact ⟨z, funext fun b ↦ funext (hz b)⟩

end Zeros

end WebsterWilliamson.QuotientStack
