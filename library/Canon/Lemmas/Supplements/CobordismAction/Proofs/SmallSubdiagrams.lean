import Canon.CobordismLurie.AnyUniverse.Proofs.Small.SubDiagram
import Canon.Lemmas.HigherCat.CylinderFillers
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.SphereLiftEquivalence
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Equivalent subdiagrams of bounded size

Let `κ` be an infinite cardinal and `Y` a diagram of Kan complexes on a countable category, each up
to homotopy a retract of a simplicial set with at most `κ` simplices in each dimension.  A
subdiagram of `Y` with at most `κ` simplices in each dimension lies in another one which is
levelwise a Kan complex weakly equivalent to `Y`.

## Main definitions

* `Supplements.IsDominated κ K`: up to homotopy `K` is a retract of a simplicial set with at most
  `κ` simplices in each dimension.

## Main results

* `Supplements.exists_subset_closed`: subsets closed under operations with at most `κ` values.
* `Supplements.exists_subDiagram_isWeakEquivalence`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open CobordismLurie.AnyUniverse Cardinal

namespace Supplements

/-- A set of at most `κ` elements lies in one which is closed under countably many finitary
operations with at most `κ` values each. -/
theorem exists_subset_closed {E P : Type} {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) [Countable P]
    (ar : P → Type) [∀ p, Finite (ar p)] (O : ∀ p, (ar p → E) → Set E) (hO : ∀ p v, #(O p v) ≤ κ)
    {S : Set E} (hS : mk S ≤ κ) :
    ∃ T : Set E, S ⊆ T ∧ mk T ≤ κ ∧ ∀ p v, (∀ i, v i ∈ T) → O p v ⊆ T := by
  let next (T : Set E) : Set E := T ∪ ⋃ q : Σ p, ar p → T, O q.1 fun i => q.2 i
  have h1 (T : Set E) (hT : mk T ≤ κ) : #(next T) ≤ κ := by
    refine (mk_union_le _ _).trans (add_le_of_le hκ hT ((mk_iUnion_le _).trans
      (mul_le_of_le hκ ?_ (ciSup_le' fun q => hO _ _))))
    rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hκ (mk_le_aleph0.trans hκ)
      (ciSup_le' fun p => ?_))
    obtain ⟨n, hn⟩ := lt_aleph0.1 (mk_lt_aleph0 (α := ar p))
    rw [mk_arrow, lift_id, lift_id, hn]
    exact (power_le_power_right hT).trans ((power_natCast κ n).trans_le (power_nat_le hκ))
  let T (n : ℕ) : Set E := next^[n] S
  have h2 (n : ℕ) : T (n + 1) = next (T n) := Function.iterate_succ_apply' next n S
  have hm : Monotone T := monotone_nat_of_le_succ fun n => (h2 n).ge.trans' Set.subset_union_left
  refine ⟨⋃ n, T n, Set.subset_iUnion T 0, (mk_iUnion_le _).trans (mul_le_of_le hκ
    (mk_le_aleph0.trans hκ) (ciSup_le' fun n => ?_)), fun p v hv => ?_⟩
  · induction n with
    | zero => exact hS
    | succ n ih => exact h2 n ▸ h1 _ ih
  · choose N hN using fun i => Set.mem_iUnion.1 (hv i)
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
    refine Set.subset_iUnion_of_subset (M + 1) ?_
    rw [h2]
    exact (Set.subset_iUnion (fun q : Σ p, ar p → T M => O q.1 fun i => q.2 i)
      ⟨p, fun i => ⟨v i, hm (hM ⟨i, rfl⟩) (hN i)⟩⟩).trans Set.subset_union_right

/-- Up to homotopy `K` is a retract of a simplicial set with at most `κ` simplices in each
dimension. -/
def IsDominated (κ : Cardinal.{0}) (K : SSet.{0}) : Prop :=
  ∃ (A : SSet.{0}) (g : K ⟶ A) (r : A ⟶ K), (∀ n, #(A.obj n) ≤ κ) ∧
    HomotopyClass.mk (g ≫ r) = HomotopyClass.mk (𝟙 K)

variable {κ : Cardinal.{0}} {K L : SSet.{0}}

/-- Domination passes to retracts up to homotopy. -/
theorem IsDominated.of_retract (h : IsDominated κ K) (i : L ⟶ K) (p : K ⟶ L)
    (hip : HomotopyClass.mk (i ≫ p) = HomotopyClass.mk (𝟙 L)) : IsDominated κ L := by
  obtain ⟨A, g, r, hA, h⟩ := h
  refine ⟨A, i ≫ g, r ≫ p, hA, Eq.trans ?_ hip⟩
  simpa using HomotopyClass.mk_comp_congr_right i (HomotopyClass.mk_comp_congr_left h p)

/-- Domination is invariant under weak equivalences of Kan complexes. -/
theorem isDominated_iff_of_isWeakEquivalence [SSet.KanComplex K] [SSet.KanComplex L] {f : K ⟶ L}
    (hf : IsWeakEquivalence f) : IsDominated κ K ↔ IsDominated κ L := by
  obtain ⟨g, h, h'⟩ := hf.exists_homotopyInverse
  exact ⟨fun hK => hK.of_retract g f h', fun hL => hL.of_retract f g h⟩

/-- Two maps to a retract up to homotopy of `A` which agree on a subobject and in `A` are homotopic
relative to the subobject. -/
theorem exists_homotopy_of_comp_eq [SSet.KanComplex K] {A : SSet.{0}} {g : K ⟶ A} {r : A ⟶ K}
    (h : HomotopyClass.mk (g ≫ r) = HomotopyClass.mk (𝟙 K)) {P M : SSet.{0}} (j : P ⟶ M) [Mono j]
    {x y : M ⟶ K} (hj : j ≫ x = j ≫ y) (hg : x ≫ g = y ≫ g) :
    ∃ H : M ⊗ Δ[1] ⟶ K, SSet.ι₀ ≫ H = x ∧ SSet.ι₁ ≫ H = y ∧
      j ▷ Δ[1] ≫ H = fst _ _ ≫ j ≫ x := by
  obtain ⟨D⟩ := nonempty_homotopy_of_mk_eq h.symm
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_cylinders j (x ▷ Δ[1] ≫ D.h) (y ▷ Δ[1] ≫ D.h)
    (by rw [← comp_whiskerRight_assoc, hj, comp_whiskerRight_assoc])
    (by rw [SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc, D.h₁, reassoc_of% hg])
  have h0 (z : M ⟶ K) : SSet.ι₀ ≫ z ▷ Δ[1] ≫ D.h = z := by
    rw [SSet.ι₀_comp_assoc, D.h₀, Category.comp_id]
  rw [h0] at h₀ h₁ hH
  exact ⟨H, h₀, h₁, hH⟩

variable {D : Type} [SmallCategory D] [CountableCategory D] {Y : D ⥤ SSet.{0}}

/-- A subdiagram of bounded size lies in one that has, for any simplex and any finite set of its
faces in the subdiagram, a simplex with these faces and the same image under given maps to
simplicial sets of bounded size. -/
theorem exists_le_isClosed (hκ : ℵ₀ ≤ κ) {A : D → SSet.{0}} (g : ∀ d, Y.obj d ⟶ A d)
    (hA : ∀ d n, #((A d).obj n) ≤ κ) (S : SubDiagram Y) (hS : ∀ c, #(S.obj c) ≤ κ) :
    ∃ Z : SubDiagram Y, S ≤ Z ∧ (∀ c, #(Z.obj c) ≤ κ) ∧
      ∀ d n (J : Finset (Σ m : ℕ, ⦋m⦌ ⟶ ⦋n⦌)) (x : (Y.obj d) _⦋n⦌),
        (∀ θ ∈ J, (Y.obj d).map θ.2.op x ∈ Z.obj (d, op ⦋θ.1⦌)) →
          ∃ y ∈ Z.obj (d, op ⦋n⦌), (∀ θ ∈ J, (Y.obj d).map θ.2.op y = (Y.obj d).map θ.2.op x) ∧
            (g d).app (op ⦋n⦌) y = (g d).app (op ⦋n⦌) x := by
  choose R hRX hR using fun d n (X : Set ((Y.obj d).obj n)) => X.exists_subset_bijOn ((g d).app n)
  let E := Σ c, (total Y).obj c
  let P := (Σ c c' : D × SimplexCategoryᵒᵖ, c ⟶ c') ⊕
    Σ (_ : D) (n : ℕ), Finset (Σ m : ℕ, ⦋m⦌ ⟶ ⦋n⦌)
  let ar : P → Type := Sum.elim (fun _ => Unit) fun p => p.2.2
  let O : ∀ p, (ar p → E) → Set E
    | .inl f, v => {y | ∃ x, v () = ⟨f.1, x⟩ ∧ y = ⟨f.2.1, (total Y).map f.2.2 x⟩}
    | .inr p, v => Sigma.mk (p.1, op ⦋p.2.1⦌) '' R p.1 (op ⦋p.2.1⦌)
      {x | ∀ θ : p.2.2, v θ = ⟨(p.1, op ⦋θ.1.1⦌), (Y.obj p.1).map θ.1.2.op x⟩}
  have (p : P) : Finite (ar p) := match p with
    | .inl _ => inferInstanceAs (Finite Unit)
    | .inr p => inferInstanceAs (Finite p.2.2)
  have hO : ∀ p v, #(O p v) ≤ κ
    | .inl f, v => by
      refine (mk_le_one_iff_set_subsingleton.2 ?_).trans (one_le_aleph0.trans hκ)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain rfl : x = y := sigma_mk_injective (hx.symm.trans hy)
      rfl
    | .inr p, v => mk_image_le.trans ((mk_le_of_injective
        (Set.injOn_iff_injective.1 (hR p.1 (op ⦋p.2.1⦌) _).injOn)).trans (hA _ _))
  have hS' : #(Set.range fun p : Σ c, S.obj c => (⟨p.1, p.2.1⟩ : E)) ≤ κ := by
    refine mk_range_le.trans ?_
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le hκ (mk_le_aleph0.trans hκ) (ciSup_le' hS))
  obtain ⟨T, hST, hT, hOT⟩ := exists_subset_closed hκ ar O hO hS'
  refine ⟨{ obj := fun c => {x | (⟨c, x⟩ : E) ∈ T}
            map := fun f x hx =>
              hOT (.inl ⟨_, _, f⟩) (fun _ => ⟨_, x⟩) (fun _ => hx) ⟨x, rfl, rfl⟩ },
    fun c x hx => hST ⟨⟨c, x, hx⟩, rfl⟩, fun c => ?_, fun d n J x hx => ?_⟩
  · refine le_trans (mk_le_of_injective (β := T) (f := fun x => ⟨⟨c, x.1⟩, x.2⟩) fun x y h => ?_) hT
    exact Subtype.ext (sigma_mk_injective (congrArg Subtype.val h))
  · let v (θ : J) : E := ⟨(d, op ⦋θ.1.1⦌), (Y.obj d).map θ.1.2.op x⟩
    have hx' : x ∈ {x | ∀ θ : J, v θ = ⟨(d, op ⦋θ.1.1⦌), (Y.obj d).map θ.1.2.op x⟩} := fun _ => rfl
    obtain ⟨y, hy, hyx⟩ := (hR d (op ⦋n⦌) _).image_eq.ge ⟨x, hx', rfl⟩
    exact ⟨y, hOT (.inr ⟨d, n, J⟩) v (fun θ => hx θ.1 θ.2) ⟨y, hy, rfl⟩,
      fun θ hθ => (sigma_mk_injective (hRX _ _ _ hy ⟨θ, hθ⟩)).symm, hyx⟩

/-- **A subdiagram of bounded size lies in an equivalent one of bounded size.** -/
theorem exists_subDiagram_isWeakEquivalence (hκ : ℵ₀ ≤ κ) (hY : ∀ d, SSet.KanComplex (Y.obj d))
    (hb : ∀ d, IsDominated κ (Y.obj d)) (S : SubDiagram Y) (hS : ∀ c, #(S.obj c) ≤ κ) :
    ∃ Z : SubDiagram Y, S ≤ Z ∧ (∀ c, #(Z.obj c) ≤ κ) ∧
      ∀ d, SSet.KanComplex (Z.diagram.obj d) ∧ IsWeakEquivalence (Z.incl.app d) := by
  choose A g r hA h using hb
  obtain ⟨Z, hSZ, hZ, hc⟩ := exists_le_isClosed hκ g hA S hS
  refine ⟨Z, hSZ, hZ, fun d => ?_⟩
  have (n : SimplexCategoryᵒᵖ) : Mono ((Z.incl.app d).app n) :=
    (mono_iff_injective _).2 (Z.incl_injective d n)
  have hi : Mono (Z.incl.app d) := NatTrans.mono_of_mono_app _
  have key {n : ℕ} (x : Δ[n] ⟶ Y.obj d) (J : Finset (Σ m : ℕ, ⦋m⦌ ⟶ ⦋n⦌))
      (hx : ∀ θ ∈ J, ∃ z : Δ[θ.1] ⟶ Z.diagram.obj d,
        z ≫ Z.incl.app d = SSet.stdSimplex.map θ.2 ≫ x) :
      ∃ y : Δ[n] ⟶ Z.diagram.obj d,
        (∀ θ ∈ J, SSet.stdSimplex.map θ.2 ≫ y ≫ Z.incl.app d = SSet.stdSimplex.map θ.2 ≫ x) ∧
        (y ≫ Z.incl.app d) ≫ g d = x ≫ g d := by
    obtain ⟨y, hy, hyJ, hyx⟩ := hc d n J (SSet.yonedaEquiv x) fun θ hθ => by
      obtain ⟨z, hz⟩ := hx θ hθ
      rw [SSet.yonedaEquiv_naturality, ← hz]
      exact (SSet.yonedaEquiv z).2
    let y' : (Z.diagram.obj d) _⦋n⦌ := ⟨y, hy⟩
    have he : SSet.yonedaEquiv.symm y' ≫ Z.incl.app d = SSet.yonedaEquiv.symm y :=
      SSet.yonedaEquiv_symm_comp _ _
    refine ⟨SSet.yonedaEquiv.symm y', fun θ hθ => ?_, ?_⟩
    · rw [he, SSet.yonedaEquiv_symm_naturality_left, hyJ θ hθ, SSet.yonedaEquiv_naturality,
        Equiv.symm_apply_apply]
    · rw [he, SSet.yonedaEquiv_symm_comp, hyx, ← SSet.yonedaEquiv_symm_comp,
        Equiv.symm_apply_apply]
  have hK : SSet.KanComplex (Z.diagram.obj d) := by
    refine SSet.KanComplex.iff.2 fun n i f hf => ?_
    obtain ⟨x, hx⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ Z.incl.app d)
    have hx' (j) (hj : j ≠ i) : SSet.stdSimplex.δ j ≫ x = f j hj ≫ Z.incl.app d := by
      rw [← SSet.horn.ι_ι i j hj, Category.assoc, ← hx, hf.ι_desc_assoc]
    obtain ⟨y, hy, -⟩ := key x ((Finset.univ.erase i).image fun j => ⟨n, SimplexCategory.δ j⟩) (by
      simp only [Finset.forall_mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun j hj => ⟨f j hj, (hx' j hj).symm⟩)
    refine ⟨y, fun j hj => (cancel_mono (Z.incl.app d)).1 ?_⟩
    rw [← hx' j hj, Category.assoc]
    exact hy _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩))
  refine ⟨hK, isWeakEquivalence_of_sphere_lifts _ fun n b c hbc => ?_⟩
  obtain ⟨y, hy, hyc⟩ : ∃ y : Δ[n] ⟶ Z.diagram.obj d,
      ∂Δ[n].ι ≫ y ≫ Z.incl.app d = ∂Δ[n].ι ≫ c ∧ (y ≫ Z.incl.app d) ≫ g d = c ≫ g d := by
    cases n with
    | zero =>
      obtain ⟨y, -, hy⟩ := key c ∅ (by simp)
      exact ⟨y, SSet.boundary.hom_ext₀, hy⟩
    | succ n =>
      obtain ⟨y, hy, hyc⟩ := key c (Finset.univ.image fun j => ⟨n, SimplexCategory.δ j⟩) (by
        simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
        exact fun j => ⟨SSet.boundary.ι j ≫ b, by rw [Category.assoc, ← hbc]; rfl⟩)
      exact ⟨y, SSet.boundary.hom_ext fun j => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        hyc⟩
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_comp_eq (h d) ∂Δ[n].ι hy.symm hyc.symm
  refine ⟨y, (cancel_mono (Z.incl.app d)).1 ?_, H, h₀, h₁, hH⟩
  rw [Category.assoc, hy, hbc]

end Supplements
