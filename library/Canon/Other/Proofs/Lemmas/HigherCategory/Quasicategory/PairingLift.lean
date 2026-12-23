import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceHorns
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex

/-!
# Extensions along pairings with invertible first edges

A map lifts along an inclusion built from horns as soon as each of these horns lifts. So an
inner fibration which lifts horns of index `0` with invertible first edge lifts along an inclusion
containing all vertices that is built from inner horns and horns of index `0` whose first edges
lie in the smaller subcomplex and are sent to equivalences.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace SSet

variable {S S' B : SSet.{u}}

variable {F : S ⟶ S'} [InnerFibration F] (hF : HasEquivalenceHornLifts F)

include hF

/-- Horns of dimension at least two other than those of last index lift, if for index `0` the
first edge is an equivalence. -/
theorem exists_lift_of_ne_last {d : ℕ} {i : Fin (d + 2)} (hd : 1 ≤ d) (hi : i ≠ Fin.last _)
    (σ : (Λ[d + 1, i] : SSet.{u}) ⟶ S) (v : (Δ[d + 1] : SSet.{u}) ⟶ S')
    (w : σ ≫ F = (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ≫ v)
    (h₀ : i = 0 → ∀ e : (Λ[d + 1, i] : SSet.{u}) _⦋1⦌, (e.1 0 : ℕ) = 0 → (e.1 1 : ℕ) = 1 →
      IsEquivalenceEdge_o (Edge.mk' (σ.app _ e))) :
    ∃ τ : (Δ[d + 1] : SSet.{u}) ⟶ S,
      (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧ τ ≫ F = v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rcases eq_or_ne i 0 with rfl | hi₀
  · exact hF σ v w (h₀ rfl (hornFirstEdge d) rfl rfl)
  · have := mem_innerFibrations F _
      (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 hi₀) (Fin.lt_last_iff_ne_last.2 hi))
    have sq : CommSq σ (Λ[d + 2, i] : (Δ[d + 2] : SSet.{u}).Subcomplex).ι F v := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

omit [InnerFibration F] hF in
/-- A map lifts along a regular pairing over a subcomplex with all vertices as soon as each of
its horns lifts, knowing that the horn has the given values at its edges in the subcomplex. -/
theorem Subcomplex.Pairing.exists_lift_of_horns {A : B.Subcomplex} (P : A.Pairing) [P.IsRegular]
    (f : (A : SSet.{u}) ⟶ S) (v : B ⟶ S') (w : f ≫ F = A.ι ≫ v)
    (hhorn : ∀ (x : P.II)
      (σ : (Λ[x.1.dim + 1, (P.isUniquelyCodimOneFace x).index rfl] : SSet.{u}) ⟶ S)
      (v' : (Δ[x.1.dim + 1] : SSet.{u}) ⟶ S'),
      σ ≫ F = (Λ[x.1.dim + 1, (P.isUniquelyCodimOneFace x).index rfl] :
        (Δ[x.1.dim + 1] : SSet.{u}).Subcomplex).ι ≫ v' →
      (∀ (g : (⦋1⦌ : SimplexCategory) ⟶ ⦋x.1.dim + 1⦌)
        (hg : stdSimplex.objEquiv.symm g ∈ Λ[x.1.dim + 1,
            (P.isUniquelyCodimOneFace x).index rfl].obj
          (op ⦋1⦌))
        (h : B.map g.op ((P.p x).1.cast (P.isUniquelyCodimOneFace x).dim_eq).simplex ∈ A.obj _),
        σ.app _ ⟨_, hg⟩ = f.app _ ⟨_, h⟩) →
      ∃ τ : (Δ[x.1.dim + 1] : SSet.{u}) ⟶ S,
        (Λ[x.1.dim + 1, (P.isUniquelyCodimOneFace x).index rfl] :
          (Δ[x.1.dim + 1] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧ τ ≫ F = v') :
    ∃ φ : B ⟶ S, A.ι ≫ φ = f ∧ φ ≫ F = v := by
  let r := P.rankFunction
  have h₀ : r.filtration 0 = A := r.filtration_bot
  let α : (n : ℕ) → A ≤ r.filtration n := fun n ↦ r.le_filtration n
  have step : ∀ (n : ℕ) (φ : (r.filtration n : SSet.{u}) ⟶ S), homOfLE (α n) ≫ φ = f →
      φ ≫ F = (r.filtration n).ι ≫ v → ∃ ψ : (r.filtration (n + 1) : SSet.{u}) ⟶ S,
        homOfLE (r.filtration_monotone n.le_succ) ≫ ψ = φ ∧
          ψ ≫ F = (r.filtration (n + 1)).ι ≫ v := by
    intro n φ hφ hφF
    have key : ∀ c : r.Cell n, ∃ τ : (Δ[c.dim + 1] : SSet.{u}) ⟶ S,
        c.horn.ι ≫ τ = c.mapHorn ≫ φ ∧ τ ≫ F = c.map ≫ v := fun c ↦ by
      refine hhorn c.s _ (c.map ≫ v) (by
        exact (congrArg (c.mapHorn ≫ ·) hφF).trans rfl) fun g hg h ↦ ?_
      rw [← hφ]
      refine congrArg (φ.app _) (Subtype.ext ?_)
      rfl
    choose τ hτ hτF using key
    have w : r.t n ≫ φ = r.m n ≫ Sigma.desc τ := by
      refine Sigma.hom_ext _ _ fun c ↦ ?_
      change c.ιSigmaHorn ≫ r.t n ≫ φ = c.ιSigmaHorn ≫ r.m n ≫ Sigma.desc τ
      rw [c.ι_t_assoc, c.ι_m_assoc, Sigma.ι_desc, hτ]
    have hp := r.isPushout n
    refine ⟨hp.desc φ (Sigma.desc τ) w, hp.inl_desc _ _ _, hp.hom_ext ?_ ?_⟩
    · exact (hp.inl_desc_assoc _ _ _ F).trans hφF
    · refine Sigma.hom_ext _ _ fun c ↦ ?_
      refine (congrArg (Sigma.ι _ c ≫ ·) (hp.inr_desc_assoc φ (Sigma.desc τ) w F)).trans ?_
      rw [Sigma.ι_desc_assoc, hτF]
      exact (c.ι_b_assoc ((r.filtration (n + 1)).ι ≫ v)).symm
  choose next hnext hnextF using step
  let ext : (n : ℕ) → {φ : (r.filtration n : SSet.{u}) ⟶ S //
      homOfLE (α n) ≫ φ = f ∧ φ ≫ F = (r.filtration n).ι ≫ v} :=
    fun n ↦ Nat.rec ⟨homOfLE h₀.le ≫ f, by
        rw [← Category.assoc, homOfLE_comp, homOfLE_refl, Category.id_comp], by
        rw [Category.assoc, w]; rfl⟩
      (fun k φ ↦ ⟨next k φ.1 φ.2.1 φ.2.2, by
        rw [← homOfLE_comp (α k) (r.filtration_monotone k.le_succ), Category.assoc, hnext, φ.2.1],
        hnextF _ _ _ _⟩) n
  have compat : ∀ {m n : ℕ} (h : m ≤ n),
      homOfLE (r.filtration_monotone h) ≫ (ext n).1 = (ext m).1 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rw [homOfLE_refl, Category.id_comp]
    | succ n h ih =>
      rw [← homOfLE_comp (r.filtration_monotone h) (r.filtration_monotone n.le_succ),
        Category.assoc, show homOfLE _ ≫ (ext (n + 1)).1 = (ext n).1 from hnext n _ _ _, ih]
  have cover : ∀ (k : SimplexCategoryᵒᵖ) (b : B.obj k), ∃ n, b ∈ (r.filtration n).obj k := by
    intro k b
    have : b ∈ (⨆ n, r.filtration n : B.Subcomplex).obj k := by
      rw [r.iSup_filtration]; trivial
    simpa using this
  choose idx hidx using cover
  have val : ∀ {k : SimplexCategoryᵒᵖ} (b : B.obj k) {n : ℕ} (h : b ∈ (r.filtration n).obj k),
      (ext (idx k b)).1.app k ⟨b, hidx k b⟩ = (ext n).1.app k ⟨b, h⟩ := by
    intro k b n h
    rw [← compat (le_max_left (idx k b) n), ← compat (le_max_right (idx k b) n)]
    rfl
  refine ⟨{ app := fun k ↦ ↾fun b ↦ (ext (idx k b)).1.app k ⟨b, hidx k b⟩
            naturality := fun k l a ↦ ?_ }, ?_, ?_⟩
  · ext b
    change (ext (idx l (B.map a b))).1.app l ⟨_, hidx l _⟩ =
      S.map a ((ext (idx k b)).1.app k ⟨b, hidx k b⟩)
    rw [val (B.map a b) ((r.filtration (idx k b)).map a (hidx k b))]
    exact NatTrans.naturality_apply (ext (idx k b)).1 a ⟨b, hidx k b⟩
  · ext k b
    change (ext (idx k b.1)).1.app k ⟨b.1, hidx k b.1⟩ = f.app k b
    rw [val b.1 (show b.1 ∈ (r.filtration 0).obj k from r.le_filtration 0 k b.2)]
    rfl
  · ext k b
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ext (idx k b)).2.2 k) ⟨b, hidx k b⟩

/-- A map lifts along a regular pairing never using a last horn, if the smaller subcomplex has
all vertices and at each horn of index `0` the first edge lies in it and goes to an equivalence. -/
theorem Subcomplex.Pairing.exists_lift {A : B.Subcomplex} (P : A.Pairing) [P.IsRegular]
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj _) (f : (A : SSet.{u}) ⟶ S) (v : B ⟶ S')
    (w : f ≫ F = A.ι ≫ v)
    (hlast : ∀ (x : P.II), (P.isUniquelyCodimOneFace x).index rfl ≠ Fin.last _)
    (hzero : ∀ (x : P.II), (P.isUniquelyCodimOneFace x).index rfl = 0 →
      ∀ g : (⦋1⦌ : SimplexCategory) ⟶ ⦋x.1.dim + 1⦌,
        (g.toOrderHom 0 : ℕ) = 0 → (g.toOrderHom 1 : ℕ) = 1 →
        ∃ h : B.map g.op ((P.p x).1.cast (P.isUniquelyCodimOneFace x).dim_eq).simplex ∈ A.obj _,
          IsEquivalenceEdge_o (Edge.mk' (f.app _ ⟨_, h⟩))) :
    ∃ φ : B ⟶ S, A.ι ≫ φ = f ∧ φ ≫ F = v := by
  have hdim : ∀ x : P.II, 1 ≤ x.1.dim := fun x ↦ by
    by_contra h
    have h0 : x.1.dim = 0 := by omega
    exact (x.1.cast h0).notMem (hA _)
  refine P.exists_lift_of_horns f v w fun x σ v' w' hσ ↦
    exists_lift_of_ne_last hF (hdim x) (hlast x) σ v' w' fun hc e he₀ he₁ ↦ ?_
  obtain ⟨e, he⟩ := e
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
  obtain ⟨h, hh⟩ := hzero x hc g he₀ he₁
  exact (hσ g he h) ▸ hh

end SSet
