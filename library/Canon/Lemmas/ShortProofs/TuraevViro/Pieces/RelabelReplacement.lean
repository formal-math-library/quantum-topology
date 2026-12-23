/-
Replacements of one surface under two namings of its discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.PartSwap
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscs

/-!
# Replacements and renamed discs

A surface closed by discs and the same surface with its discs named differently are relabellings
of one another by the identity of the vertices.  A replacement of surfaces is a replacement of
the renamed ones, with the same map.

## Main results

* `TuraevViro.Excision.IsReplacement.exists_partialMap_relabel`: **replacements.**
* `TuraevViro.Excision.IsReplacement.relabel`: the converse.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.RelativeComplex

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

variable {n : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {v₁ : ι₁ → Fin n} {S : DiscClosure K P v}
  {S₁ : DiscClosure K P v₁} {e : ι ≃ ι₁} (h : IsRelabelling S S₁ (Equiv.refl _) e)

include h in
/-- The discs have the same sides. -/
theorem walk_disc (a : ι) :
    walk S₁.toMap (S₁.base.1 (Sum.inr (e a))) = walk S.toMap (S.base.1 (Sum.inr a)) := by
  have hrot : S₁.rot = S.rot := Equiv.ext fun d => Subtype.ext (h.rot d d rfl)
  have hb : S₁.discBase (e a) = S.discBase a := Subtype.ext (h.discBase a)
  show List.iterate _ (S₁.discBase (e a)) (Function.minimalPeriod _ (S₁.discBase (e a))) =
    List.iterate _ (S.discBase a) (Function.minimalPeriod _ (S.discBase a))
  simp only [DiscClosure.toMap, hrot, hb]

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

namespace TuraevViro.Excision.IsReplacement

open ShortProofs.TuraevViroExtended.Pieces

variable {n n' nS nS' mW mM : ℕ} {ι ι₁ ιS : Type}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
  {vS : ιS → Fin nS} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ιS → Fin nS'}
  {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex SS SS' LW QW}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM} {M : PreAbstractSimplicialComplex (Fin mM)}
  {K₁ : PreAbstractSimplicialComplex (Fin n)} {P₁ : Set (Fin 3 → Fin n)}
  {K₁' : PreAbstractSimplicialComplex (Fin n')} {P₁' : Set (Fin 3 → Fin n')}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')}
  {v : ι → Fin n} {v' : ι → Fin n'} {v₁ : ι₁ → Fin n} {v₁' : ι₁ → Fin n'}
  {U : DiscClosure K P v} {U' : DiscClosure K' P' v'}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₁' P₁' v₁'} {E : ι ≃ ι₁}

/-- **A replacement of the surfaces is one of the renamed surfaces.** -/
theorem relabel (h : IsRelabelling U T (Equiv.refl _) E) (h' : IsRelabelling U' T' (Equiv.refl _) E)
    (hK : K₁ = K) (hP : P₁ = P) (hK' : K₁' = K') (hP' : P₁' = P')
    (h₀ : IsReplacement W U U' M e e' q q' g) : IsReplacement W T T' M e e' q q' g := by
  subst hK hP hK' hP'
  refine ⟨h₀.source_pushout, h₀.target_pushout, fun c => ?_⟩
  obtain ⟨j, rfl⟩ := E.surjective c
  rw [h.walk_disc j, h'.walk_disc j]
  exact h₀.disc_sides j

/-- **A replacement of the renamed surfaces is one of the surfaces, with the same map.** -/
theorem exists_partialMap_relabel (h : IsRelabelling U T (Equiv.refl _) E)
    (h' : IsRelabelling U' T' (Equiv.refl _) E) (hK : K₁ = K) (hP : P₁ = P) (hK' : K₁' = K')
    (hP' : P₁' = P') (hrep : IsReplacement W T T' M e e' q q' g)
    (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    ∃ h₀ : IsReplacement W U U' M e e' q q' g, ∀ (Y : ι₁ → Center C) (x : U.space k (Y ∘ E)),
      hrep.partialMap k Y r D (h.relabel k Y ⟨r.1, r.2.1⟩ x) =
        h'.relabel k Y ⟨r.1, r.2.1⟩ (h₀.partialMap k (Y ∘ E) r D x) := by
  classical
  subst hK hP hK' hP'
  have h₀ : IsReplacement W U U' M e e' q q' g :=
    ⟨hrep.source_pushout, hrep.target_pushout, fun j => by
      rw [← h.walk_disc j, ← h'.walk_disc j]
      exact hrep.disc_sides (E j)⟩
  refine ⟨h₀, fun Y x => ?_⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C M) := Fintype.ofFinite _
  suffices key : hrep.partialMap k Y r D ∘ₗ (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
      (h'.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ h₀.partialMap k (Y ∘ E) r D from
    LinearMap.congr_fun key x
  refine ext_insertAt k U _ fun w => PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  unfold partialMap
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  refine congrArg₂ (· • ·) rfl ?_
  let y₁ : ∀ c, 𝟙_ C ⟶ T.discSides Y w.1 c := fun c =>
    y (E.symm c) ≫ eqToHom ((h.discSides_discs Y w.1 (E.symm c)).trans (by rw [E.apply_symm_apply]))
  have hy : ∀ a, y₁ (E a) = y a ≫ eqToHom (h.discSides_discs Y w.1 a) := fun a => by
    have key : ∀ {a' : ι} (H : a' = a) (p), y a' ≫ eqToHom p =
        y a ≫ eqToHom (h.discSides_discs Y w.1 a) := by
      rintro a' rfl p
      rfl
    exact key (E.symm_apply_apply a) _
  rw [show h.relabel k Y ⟨r.1, r.2.1⟩ (insertAt k U (Y ∘ E) w (PiTensorProduct.tprod k y)) =
      insertAt k T Y w (PiTensorProduct.tprod k y₁) from
    h.relabel_stateInsert_discs k Y ⟨r.1, r.2.1⟩ r.2.2.1 w.1 w.2 y y₁ hy]
  by_cases hw : w = h₀.first k z
  · refine (LinearMap.congr_fun (transfer_comp_insertAt k T T'
        hrep.source_pushout.strictMono_inl hrep.target_pushout.strictMono_inl
        hrep.source_pushout.image_inl_mem hrep.target_pushout.image_inl_mem Y
        (discSides_mapEdge_eq T T' hrep.source_pushout.strictMono_inl
          hrep.target_pushout.strictMono_inl hrep.source_pushout.image_inl_mem
          hrep.target_pushout.image_inl_mem Y hrep.disc_sides) z hw) _).trans ?_
    refine Eq.trans ?_ (congrArg (h'.relabel k Y ⟨r.1, r.2.1⟩) (LinearMap.congr_fun
      (transfer_comp_insertAt k U U' h₀.source_pushout.strictMono_inl
        h₀.target_pushout.strictMono_inl h₀.source_pushout.image_inl_mem
        h₀.target_pushout.image_inl_mem (Y ∘ E)
        (discSides_mapEdge_eq U U' h₀.source_pushout.strictMono_inl
          h₀.target_pushout.strictMono_inl h₀.source_pushout.image_inl_mem
          h₀.target_pushout.image_inl_mem (Y ∘ E) h₀.disc_sides) z hw) _)).symm
    simp only [LinearMap.comp_apply, discTransport, PiTensorProduct.map_tprod]
    refine (h'.relabel_stateInsert_discs k Y ⟨r.1, r.2.1⟩ r.2.2.1 _ _ _ _ fun a => ?_).symm
    simp only [Linear.rightComp_apply, hy, Category.assoc, eqToHom_trans]
  · refine (LinearMap.congr_fun (transfer_comp_insertAt_of_ne k T T'
        hrep.source_pushout.strictMono_inl hrep.target_pushout.strictMono_inl
        hrep.source_pushout.image_inl_mem hrep.target_pushout.image_inl_mem Y
        (discSides_mapEdge_eq T T' hrep.source_pushout.strictMono_inl
          hrep.target_pushout.strictMono_inl hrep.source_pushout.image_inl_mem
          hrep.target_pushout.image_inl_mem Y hrep.disc_sides) z hw) _).trans ?_
    exact ((congrArg (h'.relabel k Y ⟨r.1, r.2.1⟩) (LinearMap.congr_fun
      (transfer_comp_insertAt_of_ne k U U' h₀.source_pushout.strictMono_inl
        h₀.target_pushout.strictMono_inl h₀.source_pushout.image_inl_mem
        h₀.target_pushout.image_inl_mem (Y ∘ E)
        (discSides_mapEdge_eq U U' h₀.source_pushout.strictMono_inl
          h₀.target_pushout.strictMono_inl h₀.source_pushout.image_inl_mem
          h₀.target_pushout.image_inl_mem (Y ∘ E) h₀.disc_sides) z hw) _)).trans (map_zero _)).symm

end TuraevViro.Excision.IsReplacement
