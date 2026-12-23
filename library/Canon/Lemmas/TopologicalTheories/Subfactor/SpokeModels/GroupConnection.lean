import Canon.Lemmas.TopologicalTheories.Subfactor.ConnectionSquare
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupObjects
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.ConnTable
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Tabulation
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.AutTensor
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Field
import Canon.Lemmas.Subfactor.Connection.Count

/-!
# The bounds of a near group from a connection with translations

Let `α` be a connection out of the graph of a table and `θ k` automorphisms of the table that
compose as a finite abelian group. The numbers of vertical edges of `α` out of one vertex and
flat fields from the products of `α ᾱ` with the translations into `(α ᾱ)(α ᾱ)` give the bounds
`FarTopology.Subfactor.GroupBounds` of `α ᾱ` and the connections of the translations, and a full
faithful monoidal functor keeps them.

## Main definitions

* `FarTopology.Subfactor.algebraCount`: the matrix of `α ᾱ` from that of `α`.
* `FarTopology.Subfactor.CountBounds`: the tests on the numbers of edges.
* `FarTopology.Subfactor.translation`: the connection of a translation as an object.

## Main results

* `FarTopology.Subfactor.groupBounds_of_counts`
* `FarTopology.Subfactor.GroupBounds.map`
-/

open CategoryTheory MonoidalCategory Limits Module Subfactor SmallIndexSubfactors
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

universe v u

namespace FarTopology.Subfactor

/-- The matrix of `α ᾱ` for the matrix `c` of `α`. -/
def algebraCount {n m : ℕ} (c : Fin n → Fin m → ℕ) (a b : Fin n) : ℕ :=
  ∑ x, c a x * c b x

/-- The tests on the matrix `c` of `α`, read at the vertex `v`, with the translations `σ k`. -/
structure CountBounds (ι : Type) [AddCommGroup ι] [Fintype ι] [DecidableEq ι] {n m : ℕ}
    (c : Fin n → Fin m → ℕ) (σ : ι → Fin n → Fin n) (v : Fin n) : Prop where
  /-- The unit. -/
  unit : algebraCount c v v ≤ 1
  /-- `α ᾱ`. -/
  gen : ∑ b, algebraCount c v b * algebraCount c v b ≤ 2
  /-- The square of `α ᾱ`. -/
  square : ∑ b, (∑ x, algebraCount c v x * algebraCount c x b) *
    (∑ x, algebraCount c v x * algebraCount c x b) ≤ 12 + Fintype.card ι
  /-- The translations and `α ᾱ`. -/
  translate : ∀ k, k ≠ 0 → algebraCount c v (σ k v) = 0
  /-- The translates of `α ᾱ` and `α ᾱ`. -/
  translate_gen : ∀ k, k ≠ 0 →
    ∑ b, algebraCount c v b * algebraCount c (σ k v) b = 0
  /-- The translates on the two sides. -/
  twist : ∀ k j, ∑ b, algebraCount c (σ j v) b *
    (∑ x, algebraCount c v x * if σ k x = b then 1 else 0) ≤
      (if k = j then 1 else 0) + if j = -k then 1 else 0

variable {C₀ : Type} [Zero C₀] [One C₀] [Add C₀] [Neg C₀] [Mul C₀] [DecidableEq C₀]
  {P : Coding C₀} {T : GraphTable C₀} (hT : T.check P = true)

/-- The connection of a translation, as an object of the category of connections. -/
noncomputable abbrev translation {θ : T.Automorphism} (h : θ.check = true) :
    ConnCat (ConnTable.upperGraph hT) :=
  GraphTable.Automorphism.conn hT h

variable {ι : Type} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {θ : ι → T.Automorphism} (hθ : ∀ k, (θ k).check = true)

/-- **The bounds from the numbers of edges and the flat fields.** -/
theorem groupBounds_of_counts {m : ℕ} {L : StringGraph} (α : Connection (ConnTable.upperGraph hT) L)
    (e : Fin m ≃ L.V) (c : Fin T.n → Fin m → ℕ) (hc : ∀ a x, α.count a (e x) = c a x)
    (hconn : StringGraph.IsConnected (ConnTable.upperGraph hT))
    (hcomp : ∀ a b x, GraphTable.Automorphism.equiv (hθ b)
      (GraphTable.Automorphism.equiv (hθ a) x) = GraphTable.Automorphism.equiv (hθ (a + b)) x)
    (hzero : ∀ x, GraphTable.Automorphism.equiv (hθ 0) x = x) (v : Fin T.n)
    (hb : CountBounds ι c (fun k => GraphTable.Automorphism.equiv (hθ k)) v)
    (hfield : ∀ k, k ≠ 0 → ∃ j, (j = k ∨ j = -k) ∧ ∃ x, x ∈ Connection.Flat
      ((α.comp α.dual).comp (GraphTable.Automorphism.conn hT (hθ j)))
      ((α.comp α.dual).comp (α.comp α.dual)) ∧ x ≠ 0)
    (h1 : finrank ℂ (𝟙_ (ConnCat (ConnTable.upperGraph hT)) ⟶ (connSquare α)) = 1) :
    GroupBounds ι (connSquare α) fun k => translation hT (hθ k) := by
  have hG : ∀ a b : Fin T.n,
      Connection.count (K := ConnTable.upperGraph hT) (L := ConnTable.upperGraph hT)
        (α.comp α.dual) a b = algebraCount c a b := fun a b => by
    rw [Connection.count_comp]
    exact (Fintype.sum_equiv e _ _ fun x => by
      rw [Connection.count_dual, hc, hc]).symm
  have hS : ∀ k (a b : Fin T.n),
      Connection.count (K := ConnTable.upperGraph hT) (L := ConnTable.upperGraph hT)
        (translation hT (hθ k)) a b =
      if GraphTable.Automorphism.equiv (hθ k) a = b then 1 else 0 := fun k a b => by
    dsimp only [translation, GraphTable.Automorphism.conn]
    exact Connection.count_ofAut _ _ _ _ _ _
  have htensor : ∀ (γ δ : ConnCat (ConnTable.upperGraph hT)) (a b : Fin T.n),
      Connection.count (K := ConnTable.upperGraph hT) (L := ConnTable.upperGraph hT)
          (γ ⊗ δ : ConnCat (ConnTable.upperGraph hT)) a b =
        ∑ x : Fin T.n,
          Connection.count (K := ConnTable.upperGraph hT) (L := ConnTable.upperGraph hT) γ a x *
            Connection.count (K := ConnTable.upperGraph hT) (L := ConnTable.upperGraph hT) δ x b :=
    fun γ δ a b => Connection.count_comp (K := ConnTable.upperGraph hT)
      (L := ConnTable.upperGraph hT) (M := ConnTable.upperGraph hT) γ δ a b
  have hle := fun (X Y : ConnCat (ConnTable.upperGraph hT)) =>
    Connection.finrank_hom_le_sum_count hconn X Y v
  have hne : ∀ {X Y : ConnCat (ConnTable.upperGraph hT)}, (∃ f : X ⟶ Y, f ≠ 0) →
      finrank ℂ (X ⟶ Y) ≠ 0 :=
    fun {X Y} hf => by
      have := Connection.finite_hom hconn X Y
      exact (Module.finrank_pos_iff_exists_ne_zero.2 hf).ne'
  refine ⟨?_, fun a b => ?_, h1, (hle _ _).trans ?_, (hle _ _).trans ?_, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_, fun k j => (hle _ _).trans ?_⟩
  · have key : ∀ (η : (ConnTable.upperGraph hT).V ≃ (ConnTable.upperGraph hT).V) p q r,
        η = Equiv.refl _ →
        Nonempty (Iso (C := ConnCat (ConnTable.upperGraph hT)) (Connection.ofAut η p q r)
          (𝟙_ (ConnCat (ConnTable.upperGraph hT)))) := by
      rintro η p q r rfl
      exact ⟨Iso.refl _⟩
    dsimp only [translation, GraphTable.Automorphism.conn]
    exact key _ _ _ _ (Equiv.ext hzero)
  · dsimp only [translation, GraphTable.Automorphism.conn]
    exact nonempty_ofAut_tensor_ofAut_iso _ _ _ _ _ _ _ _ _ _ _ _ (hcomp a b)
  · simp only [hG]
    exact hb.gen
  · simp only [htensor, hG]
    exact hb.square
  · refine Nat.eq_zero_of_le_zero ((hle _ _).trans (le_of_eq ?_))
    simp only [hG, hS, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    exact hb.translate k hk
  · refine Nat.eq_zero_of_le_zero ((hle _ _).trans (le_of_eq ?_))
    simp only [htensor, hG, hS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact hb.translate_gen k hk
  · obtain ⟨j, hj, x, hx, h0⟩ := hfield k hk
    have := hne (Connection.exists_hom_ne_zero_of_mem_flat hconn _ _ hx h0)
    rcases hj with rfl | rfl
    exacts [Or.inl this, Or.inr this]
  · refine le_trans (le_of_eq ?_) (hb.twist k j)
    simp only [htensor, hG, hS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]

section Map

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {D₀ : Type*} [Category D₀] [Preadditive D₀] [Linear ℂ D₀] [MonoidalCategory D₀]

omit [MonoidalCategory D] [MonoidalCategory D₀] in
/-- A full faithful linear functor keeps the numbers of morphisms. -/
theorem finrank_hom_functor (Φ : D₀ ⥤ D) [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    {d d' : D₀} {A B : D} (eA : Φ.obj d ≅ A) (eB : Φ.obj d' ≅ B) :
    finrank ℂ (A ⟶ B) = finrank ℂ (d ⟶ d') := by
  rw [← finrank_hom_congr (k := ℂ) eA eB]
  exact (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := d) (Y := d'))
    ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm

/-- The bounds pass to the images under a full faithful monoidal functor. -/
theorem GroupBounds.map {G₀ : D₀} {S₀ : ι → D₀} (h : GroupBounds ι G₀ S₀) (Φ : D₀ ⥤ D)
    [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful] {G : D} (e : Φ.obj G₀ ≅ G) :
    GroupBounds ι G fun k => Φ.obj (S₀ k) := by
  let u : Φ.obj (𝟙_ D₀) ≅ 𝟙_ D := (Functor.Monoidal.εIso Φ).symm
  have t : ∀ {d d' : D₀} {A B : D}, (Φ.obj d ≅ A) → (Φ.obj d' ≅ B) →
      (Φ.obj (d ⊗ d') ≅ A ⊗ B) := fun eA eB =>
    (Functor.Monoidal.μIso Φ _ _).symm ≪≫ MonoidalCategory.tensorIso eA eB
  let r := fun k => Iso.refl (Φ.obj (S₀ k))
  obtain ⟨e0⟩ := h.unit
  exact ⟨⟨Φ.mapIso e0 ≪≫ u⟩,
    fun a b => (h.add a b).map fun i => (t (r a) (r b)).symm ≪≫ Φ.mapIso i,
    (finrank_hom_functor Φ u e).trans h.hom_unit_G,
    (finrank_hom_functor Φ e e).trans_le h.hom_G_G,
    (finrank_hom_functor Φ (t e e) (t e e)).trans_le h.hom_GG_GG,
    fun k hk => (finrank_hom_functor Φ (r k) e).trans (h.hom_S_G k hk),
    fun k hk => (finrank_hom_functor Φ (t (r k) e) e).trans (h.hom_SG_G k hk),
    fun k hk => (h.hom_GS_GG k hk).imp (finrank_hom_functor Φ (t e (r k)) (t e e)).trans_ne
      (finrank_hom_functor Φ (t e (r (-k))) (t e e)).trans_ne,
    fun k j => (finrank_hom_functor Φ (t e (r k)) (t (r j) e)).trans_le (h.hom_GS_SG k j)⟩

end Map

end FarTopology.Subfactor
