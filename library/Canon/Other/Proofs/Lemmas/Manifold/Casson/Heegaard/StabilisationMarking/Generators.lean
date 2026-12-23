import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic

/-!
# Standard generators after a handle is collapsed

Standard generators of a surface group stay standard when their pairs are rotated. A surjection
onto a surface group of one genus less that kills the last pair takes the other pairs to standard
generators, as surface groups are residually finite and so Hopfian. Likewise a family of
generators of a free group of the same rank is free.

## Main results

* `Canon.SurfaceWord.injective_of_surjective_surfaceGroup`
* `Canon.CharacterVariety.IsStandardSurfaceGenerators.rotate`
* `Canon.CharacterVariety.IsStandardSurfaceGenerators.collapse_last`
* `Canon.CassonHeegaard.bijective_lift_of_surjective`
-/

noncomputable section

open Function
open scoped commutatorElement MatrixGroups

namespace Canon

open CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace SurfaceWord

/-- A surjective endomorphism of an orientable surface group is injective. -/
theorem injective_of_surjective_surfaceGroup {g : ℕ} {f : SurfaceGroup g →* SurfaceGroup g}
    (hf : Surjective f) : Injective f := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_hom_freeGroup_orientableWord g hne
  obtain ⟨n, _, p, hp⟩ := exists_hom_finite_ne_one hφ
  have : Finite (SurfaceGroup g →* SL(2, ZMod n)) :=
    Finite.of_injective (fun σ (x : Fin g × Fin 2) => σ (PresentedGroup.of x))
      fun σ τ h => PresentedGroup.ext (congrFun h)
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.1
    fun (q q' : SurfaceGroup g →* SL(2, ZMod n)) (h : q.comp f = q'.comp f) =>
      (MonoidHom.cancel_right hf).1 h) (p.comp φ)
  exact hp (show (p.comp φ) w = 1 by rw [← hq]; simp [hw])

/-- The relator with its pairs rotated is the conjugate of the relator by the first commutator. -/
theorem map_finRotate_orientableWord (g : ℕ) :
    FreeGroup.map (Prod.map (finRotate (g + 1)) id) (orientableWord (g + 1)) =
      ⁅FreeGroup.of ((0 : Fin (g + 1)), (0 : Fin 2)), FreeGroup.of (0, 1)⁆⁻¹ *
        orientableWord (g + 1) *
          ⁅FreeGroup.of ((0 : Fin (g + 1)), (0 : Fin 2)), FreeGroup.of (0, 1)⁆ := by
  conv_lhs => rw [orientableWord, List.ofFn_succ', List.prod_concat]
  conv_rhs => rw [orientableWord, List.ofFn_succ, List.prod_cons]
  simp only [map_mul, map_list_prod, List.map_ofFn, comp_def, map_commutatorElement,
    FreeGroup.map.of, Prod.map_apply, id_eq, inv_mul_cancel_left]
  rw [finRotate_last]
  congr 1
  congr 1
  refine List.ofFn_inj.2 (funext fun i => ?_)
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

end SurfaceWord

namespace CharacterVariety.IsStandardSurfaceGenerators

variable {π : Type*} [Group π] {g : ℕ} {a b : Fin (g + 1) → π}

/-- Standard generators with their pairs rotated are standard generators. -/
theorem rotate (h : IsStandardSurfaceGenerators a b) :
    IsStandardSurfaceGenerators (a ∘ finRotate (g + 1)) (b ∘ finRotate (g + 1)) := by
  set L := FreeGroup.lift fun p : Fin (g + 1) × Fin 2 => ![a p.1, b p.1] p.2
  obtain ⟨e, he'⟩ : ∃ e : FreeGroup (Fin (g + 1) × Fin 2) ≃* FreeGroup (Fin (g + 1) × Fin 2),
      ∀ x, e x = FreeGroup.map (Prod.map (finRotate (g + 1)) id) x :=
    ⟨FreeGroup.freeGroupCongr ((finRotate (g + 1)).prodCongr (Equiv.refl (Fin 2))), fun _ => rfl⟩
  have hL : (FreeGroup.lift fun p : Fin (g + 1) × Fin 2 =>
      ![(a ∘ finRotate _) p.1, (b ∘ finRotate _) p.1] p.2) = L.comp e.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun p => ?_
    simp [L, he']
  refine ⟨?_, ?_⟩
  · rw [hL]
    exact h.surjective.comp e.surjective
  set W := SurfaceWord.orientableWord (g + 1)
  set C := Subgroup.normalClosure {W}
  set c := ⁅FreeGroup.of ((0 : Fin (g + 1)), (0 : Fin 2)),
    FreeGroup.of ((0 : Fin (g + 1)), (1 : Fin 2))⁆
  have hW : W ∈ C := Subgroup.subset_normalClosure rfl
  have heW : e W = c⁻¹ * W * c := by rw [he', SurfaceWord.map_finRotate_orientableWord]
  have hn : C.Normal := Subgroup.normalClosure_normal
  have hback : C ≤ C.comap e.symm.toMonoidHom := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    show e.symm W ∈ C
    rw [show W = c * e W * c⁻¹ by rw [heW]; group, map_mul, map_mul, map_inv, e.symm_apply_apply]
    exact hn.conj_mem _ hW _
  have hforth : C ≤ C.comap e.toMonoidHom := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    show e W ∈ C
    rw [heW]
    exact hn.conj_mem' _ hW _
  rw [hL]
  refine Subgroup.ext fun x => ?_
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, h.ker_eq]
  exact ⟨fun hx => by simpa using hback hx, fun hx => hforth hx⟩

/-- A surjection onto a surface group of one genus less which kills the last pair takes the other
pairs to standard generators. -/
theorem collapse_last (h : IsStandardSurfaceGenerators a b) {π' : Type*} [Group π'] {r : π →* π'}
    (hr : Surjective r) (e : π' ≃* SurfaceGroup g) (ha : r (a (Fin.last g)) = 1)
    (hb : r (b (Fin.last g)) = 1) :
    IsStandardSurfaceGenerators (fun i => r (a i.castSucc)) fun i => r (b i.castSucc) := by
  set R := FreeGroup.lift fun p : Fin g × Fin 2 => ![r (a p.1.castSucc), r (b p.1.castSucc)] p.2
  have hrange : Surjective R := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := hr y
    obtain ⟨w, rfl⟩ := h.surjective x
    suffices ((r.comp (FreeGroup.lift fun p : Fin (g + 1) × Fin 2 =>
        ![a p.1, b p.1] p.2)).range ≤ R.range) from this ⟨w, rfl⟩
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨⟨i, s⟩, rfl⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact ⟨1, by fin_cases s <;> simp [ha, hb]⟩
    | cast i => exact ⟨FreeGroup.of (i, s), by fin_cases s <;> simp [R]⟩
  have hrel : R (SurfaceWord.orientableWord g) = 1 := by
    have h1 : (r.comp (FreeGroup.lift fun p : Fin (g + 1) × Fin 2 => ![a p.1, b p.1] p.2))
        (SurfaceWord.orientableWord (g + 1)) = 1 := by
      rw [MonoidHom.comp_apply, (MonoidHom.mem_ker.1 (h.ker_eq.ge
        (Subgroup.subset_normalClosure rfl))), map_one]
    rw [CassonHeegaard.orientableWord_succ_last, map_mul, map_commutatorElement] at h1
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha, hb, commutatorElement_one_left, mul_one] at h1
    refine Eq.trans ?_ h1
    exact DFunLike.congr_fun (FreeGroup.ext_hom R ((r.comp (FreeGroup.lift
      fun p : Fin (g + 1) × Fin 2 => ![a p.1, b p.1] p.2)).comp (FreeGroup.map
        fun j : Fin g × Fin 2 => (j.1.castSucc, j.2))) fun ⟨i, s⟩ => by fin_cases s <;> simp [R]) _
  let f : SurfaceGroup g →* SurfaceGroup g := e.toMonoidHom.comp
    (PresentedGroup.toGroup (f := fun p : Fin g × Fin 2 =>
      ![r (a p.1.castSucc), r (b p.1.castSucc)] p.2) fun x hx =>
        (Set.mem_singleton_iff.1 hx).symm ▸ hrel)
  have hf : ∀ x, f (PresentedGroup.mk _ x) = e (R x) := fun x =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f.comp (PresentedGroup.mk _))
      (e.toMonoidHom.comp R) fun p => congrArg e (PresentedGroup.toGroup.of _) |>.trans
        (by simp [R])) x
  have hinj : Injective f := SurfaceWord.injective_of_surjective_surfaceGroup fun y => by
    obtain ⟨x, hx⟩ := hrange (e.symm y)
    exact ⟨PresentedGroup.mk _ x, by rw [hf, hx, e.apply_symm_apply]⟩
  refine ⟨hrange, le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 hrel))⟩
  refine (QuotientGroup.eq_one_iff x).1 (hinj ?_)
  show f (PresentedGroup.mk _ x) = f 1
  rw [hf, MonoidHom.mem_ker.1 hx, map_one, map_one]

end CharacterVariety.IsStandardSurfaceGenerators

namespace CassonHeegaard

/-- As many generators of a free group as its rank are free generators. -/
theorem bijective_lift_of_surjective {n : ℕ} {π : Type*} [Group π] (e : π ≃* FreeGroup (Fin n))
    {v : Fin n → π} (hv : Surjective (FreeGroup.lift v)) : Bijective (FreeGroup.lift v) :=
  ⟨(Injective.of_comp_iff e.injective _).1
    (injective_of_surjective_freeGroup (f := e.toMonoidHom.comp (FreeGroup.lift v))
      (e.surjective.comp hv)), hv⟩

end CassonHeegaard

end Canon

end
