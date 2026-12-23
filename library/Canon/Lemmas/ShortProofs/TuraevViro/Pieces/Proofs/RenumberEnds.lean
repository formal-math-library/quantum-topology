/-
The map of a relative complex between two renumbered ends with renamed discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.RenumberMap
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesReindex
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReplacement
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelSquare

/-!
# Renumbered ends with renamed discs

The map of a relative complex with renumbered vertices and renamed discs intertwines the
relabellings of its two ends, when the sides of the discs keep their directions.

## Main results

* `map_renumber_ends`: the renumbered map.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces

namespace ShortProofs.TuraevViroExtended

variable {nS nS' n' n'' m m' : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin nS)}
  {P : Set (Fin 3 → Fin nS)} {v : ι → Fin nS} {K₁ : PreAbstractSimplicialComplex (Fin nS')}
  {P₁ : Set (Fin 3 → Fin nS')} {v₁ : ι' → Fin nS'} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι' → Fin n''} {S : DiscClosure K P v}
  {S₁ : DiscClosure K₁ P₁ v₁} {T : DiscClosure K' P' v'} {T₁ : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)} {f : Fin m ≃ Fin m'}
  {Q' : Set (Fin 4 → Fin m')} {σ₀ : Fin nS ≃ Fin nS'} {σ : Fin n' ≃ Fin n''} {e : ι ≃ ι'}

/-- A relabelling is one of the closure with renamed discs, the discs keeping their names. -/
theorem IsRelabelling.of_renamed {v₂ : ι' → Fin nS} {S₂ : DiscClosure K P v₂}
    (h : IsRelabelling S S₁ σ₀ e) (b : IsRelabelling S S₂ (Equiv.refl _) e) :
    IsRelabelling S₂ S₁ σ₀ (Equiv.refl ι') where
  edge_iff := h.edge_iff
  rot d d' hd := by
    rw [show S₂.rot d = S.rot d from Subtype.ext (b.rot d d rfl)]
    exact h.rot d d' hd
  discBase a := by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [show S₂.discBase (e a) = S.discBase a from Subtype.ext (b.discBase a)]
    exact h.discBase a

/-- **The renumbered map**: it intertwines the relabellings of the ends. -/
theorem map_renumber_ends (h₀ : IsRelabelling S S₁ σ₀ e) (h : IsRelabelling T T₁ σ e)
    (W : RelativeComplex S T L Q) (W' : RelativeComplex S₁ T₁ (L.map f) Q')
    (hs : ∀ a, W'.source (σ₀ a) = f (W.source a)) (ht : ∀ a, W'.target (σ a) = f (W.target a))
    (hdisc : ∀ j, ∀ d ∈ walk S.toMap (S.base.1 (Sum.inr j)),
      (d.1.2 < d.1.1 ↔ σ₀ d.1.2 < σ₀ d.1.1))
    (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [Fintype ι] [Fintype ι']
    (Y : ι' → Center C)
    (hQQ' : ∀ w : Fin 4 → Fin m, Function.Injective w → Finset.univ.image w ∈ L.faces →
      (f ∘ w ∈ Q' ↔ w ∈ Q))
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W'.map k Y r D ∘ₗ (h₀.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
      (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ W.map k (Y ∘ e) r D := by
  classical
  obtain ⟨S₂⟩ := nonempty_discClosure_rename (v' := v ∘ e.symm) S rfl rfl e fun a => by simp
  obtain ⟨T₂⟩ := nonempty_discClosure_rename (v' := v' ∘ e.symm) T rfl rfl e fun a => by simp
  have b₀ := IsRelabelling.of_marked_eq S S₂ rfl rfl e fun a => by simp
  have b := IsRelabelling.of_marked_eq T T₂ rfl rfl e fun a => by simp
  let W₂ : RelativeComplex S₂ T₂ L Q :=
    { W with
      common_faces := fun a ha a' ha' he => by
        obtain ⟨j, d, hd, hsub⟩ := W.common_faces a ha a' ha' he
        exact ⟨e j, d, by rwa [b₀.walk_disc j], hsub⟩
      disc_sides := fun j => by
        obtain ⟨j, rfl⟩ := e.surjective j
        rw [b₀.walk_disc j, b.walk_disc j]
        exact W.disc_sides j }
  have H := map_renumber_ends_refl (IsRelabelling.of_renamed h₀ b₀) (IsRelabelling.of_renamed h b)
    W₂ W' hs ht (fun j d hd => by
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [b₀.walk_disc j] at hd
      exact hdisc j d hd) k Y hQQ' r D
  have H₂ := IsRelabelling.map_comp_relabel_discs b₀ k Y b W W₂ rfl rfl r D
  have sq : ∀ {n₀ n₁ : ℕ} {A : PreAbstractSimplicialComplex (Fin n₀)}
      {R : Set (Fin 3 → Fin n₀)} {u : ι → Fin n₀} {U : DiscClosure A R u} {u₂ : ι' → Fin n₀}
      {U₂ : DiscClosure A R u₂} {A₁ : PreAbstractSimplicialComplex (Fin n₁)}
      {R₁ : Set (Fin 3 → Fin n₁)} {u₁ : ι' → Fin n₁} {U₁ : DiscClosure A₁ R₁ u₁}
      {τ : Fin n₀ ≃ Fin n₁} (b : IsRelabelling U U₂ (Equiv.refl _) e)
      (g : IsRelabelling U U₁ τ e) (g₂ : IsRelabelling U₂ U₁ τ (Equiv.refl ι'))
      (x : U.space k (Y ∘ e)),
      g₂.relabel k Y ⟨r.1, r.2.1⟩ (b.relabel k Y ⟨r.1, r.2.1⟩ x) =
        g.relabel k Y ⟨r.1, r.2.1⟩ x := by
    intro n₀ n₁ A R u U u₂ U₂ A₁ R₁ u₁ U₁ τ b g g₂ x
    have b' := IsRelabelling.of_marked_eq U₁ U₁ rfl rfl (Equiv.refl ι') fun _ => rfl
    refine (IsRelabelling.relabel_square k Y ⟨r.1, r.2.1⟩ r.2.2.1 rfl rfl rfl rfl b b' g g₂ rfl
      x).trans ?_
    refine (IsRelabelling.relabel_refl_discs k Y ⟨r.1, r.2.1⟩ r.2.2.1 b' _).trans ?_
    exact congrArg (g.relabel k Y ⟨r.1, r.2.1⟩)
      (show spaceCast k U _ x = x by simp [spaceCast])
  refine LinearMap.ext fun x => ?_
  refine (congrArg (W'.map k Y r D) (sq b₀ h₀ (IsRelabelling.of_renamed h₀ b₀) x).symm).trans ?_
  refine (LinearMap.congr_fun H _).trans ?_
  refine (congrArg ((IsRelabelling.of_renamed h b).relabel k Y ⟨r.1, r.2.1⟩)
    (LinearMap.congr_fun H₂ x)).trans ?_
  exact sq b h (IsRelabelling.of_renamed h b) _

end ShortProofs.TuraevViroExtended
