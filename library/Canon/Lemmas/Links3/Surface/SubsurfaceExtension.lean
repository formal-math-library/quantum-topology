import Canon.Lemmas.Links3.Surface.BoundaryAut
import Canon.Published3.Surface.SubsurfaceExtension

/-!
# The extension of mapping classes from a subsurface and the boundary word

The boundary word of the surface is the product of an element that every extension fixes and of the
boundary word of the subsurface.  So an extension fixes the boundary word exactly when the given
automorphism fixes that of the subsurface.

## Main results

* `Published3.BoundaryAut.stabilise_mem_iff`: which extensions fix the boundary word.
* `Published3.BoundaryAut.stabilise_mem_torelli`: extensions of elements of the Torelli group.
-/

open commutatorElement

namespace Published3

/-- A partial product of factors of which all but those at the places `e j` are trivial. -/
theorem partialProd_extend {G : Type*} [Monoid G] {k g : ℕ} (e : Fin k ↪o Fin g) (c : Fin k → G)
    (i : Fin (g + 1)) (j : Fin (k + 1)) (h : ∀ l, (e l).1 < i.1 ↔ l.1 < j.1) :
    Fin.partialProd (Function.extend e c 1) i = Fin.partialProd c j := by
  induction i using Fin.induction generalizing j with
  | zero =>
    have hj : j = 0 := by
      by_contra hj
      have h1 := (h ⟨0, by omega⟩).2 (Nat.pos_of_ne_zero fun h2 => hj (Fin.ext h2))
      exact absurd h1 (Nat.not_lt_zero _)
    rw [hj, Fin.partialProd_zero, Fin.partialProd_zero]
  | succ i ih =>
    rw [Fin.partialProd_succ]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hi
      have hj : j = l.succ := by
        refine Fin.ext (le_antisymm ?_ ?_)
        · by_contra hlt
          have h1 : l.1 + 1 < j.1 := by simpa using hlt
          have h2 := (h ⟨l.1 + 1, by omega⟩).2 h1
          have h3 : e l < e ⟨l.1 + 1, by omega⟩ :=
            e.lt_iff_lt.2 (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
          have h4 : (e l).1 < (e ⟨l.1 + 1, by omega⟩).1 := h3
          have h5 : ((e l).succ : Fin (g + 1)).1 = (e l).1 + 1 := rfl
          omega
        · exact (h l).1 (Nat.lt_succ_self _)
      rw [hj, Fin.partialProd_succ, e.injective.extend_apply, ih l.castSucc fun l' => e.lt_iff_lt]
    · rw [Function.extend_apply' _ _ _ hi, Pi.one_apply, mul_one]
      refine ih j fun l => ?_
      rw [← h l]
      have h1 : (e l).1 ≠ i.1 := fun h2 => hi ⟨l, Fin.ext h2⟩
      have h2 : (i.succ : Fin (g + 1)).1 = i.1 + 1 := rfl
      have h3 : (i.castSucc : Fin (g + 1)).1 = i.1 := rfl
      omega

/-- An initial segment of the places is an initial segment of the chosen ones. -/
theorem exists_forall_lt_iff {k g : ℕ} (e : Fin k ↪o Fin g) (i : Fin (g + 1)) :
    ∃ j : Fin (k + 1), ∀ l, (e l).1 < i.1 ↔ l.1 < j.1 := by
  classical
  have hex : ∃ n, ∀ h : n < k, ¬ (e ⟨n, h⟩).1 < i.1 := ⟨k, fun h => absurd h (lt_irrefl k)⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_le fun h => absurd h (lt_irrefl k))⟩,
    fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hl
    have h1 : Nat.find hex ≤ l.1 := not_lt.1 hl
    have h2 : e ⟨Nat.find hex, h1.trans_lt l.2⟩ ≤ e l := e.le_iff_le.2 h1
    exact Nat.find_spec hex (h1.trans_lt l.2) (lt_of_le_of_lt h2 h)
  · have h1 := Nat.find_min hex h
    push Not at h1
    exact h1.2

namespace BoundaryAut

variable {k g : ℕ} (e : Fin k ↪o Fin g)

/-- The extension acts on the chosen handles as the given automorphism. -/
theorem stabilise_map (φ : MulAut (FreeGroup (Fin k × Fin 2))) (w : FreeGroup (Fin k × Fin 2)) :
    stabilise e φ (FreeGroup.map (Prod.map e id) w) = FreeGroup.map (Prod.map e id) (φ w) :=
  extendFreeAut_map _ _ φ w

/-- The boundary word of the first `i` handles is the product of an element that all extensions fix
and of the commutators of the chosen handles among them. -/
theorem exists_partialProd_eq (i : Fin (g + 1)) : ∃ q : FreeGroup (Fin g × Fin 2),
    (∀ φ, stabilise e φ q = q) ∧ Fin.partialProd (fun j : Fin g =>
      ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) i =
        q * FreeGroup.map (Prod.map e id) (Fin.partialProd (Function.extend e (fun j =>
          ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) 1) i) := by
  induction i using Fin.induction with
  | zero => exact ⟨1, fun φ => map_one _, by simp⟩
  | succ i ih =>
    obtain ⟨q, hq, h⟩ := ih
    rw [Fin.partialProd_succ, Fin.partialProd_succ, h]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hi
      refine ⟨q, hq, ?_⟩
      rw [e.injective.extend_apply, map_mul, mul_assoc, map_commutatorElement, FreeGroup.map.of,
        FreeGroup.map.of]
      rfl
    · rw [Function.extend_apply' _ _ _ hi, Pi.one_apply, mul_one]
      set p := Fin.partialProd (Function.extend e (fun j =>
        ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) 1) i.castSucc with hp
      refine ⟨q * ⁅FreeGroup.map (Prod.map e id) p * FreeGroup.of (i, (0 : Fin 2)) *
        (FreeGroup.map (Prod.map e id) p)⁻¹, FreeGroup.map (Prod.map e id) p *
          FreeGroup.of (i, (1 : Fin 2)) * (FreeGroup.map (Prod.map e id) p)⁻¹⁆, fun φ => ?_, ?_⟩
      · have h1 : ∀ t : Fin 2, stabilise e φ (FreeGroup.map (Prod.map e id) p *
            FreeGroup.of (i, t) * (FreeGroup.map (Prod.map e id) p)⁻¹) =
            FreeGroup.map (Prod.map e id) p * FreeGroup.of (i, t) *
              (FreeGroup.map (Prod.map e id) p)⁻¹ := fun t =>
          extendFreeAut_conj _ _ φ fun ⟨x, hx⟩ => hi ⟨x.1, congrArg Prod.fst hx⟩
        rw [map_mul, hq, map_commutatorElement, h1, h1]
      · simp only [commutatorElement_def]
        group

/-- The boundary word of the surface is the product of an element that all extensions fix and of the
boundary word of the subsurface. -/
theorem exists_surfaceWord_eq : ∃ q : FreeGroup (Fin g × Fin 2),
    (∀ φ, stabilise e φ q = q) ∧ FreeGroup.mk (FlatConnection.surfaceWord g) =
      q * FreeGroup.map (Prod.map e id) (FreeGroup.mk (FlatConnection.surfaceWord k)) := by
  have hlast : ∀ (n : ℕ), FreeGroup.mk (FlatConnection.surfaceWord n) =
      Fin.partialProd (fun j : Fin n =>
        ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) (Fin.last n) := fun n => by
    rw [mk_surfaceWord, Fin.partialProd, List.take_of_length_le (by simp)]
  obtain ⟨q, hq, h⟩ := exists_partialProd_eq e (Fin.last g)
  refine ⟨q, hq, ?_⟩
  rw [hlast, hlast, h, partialProd_extend e _ (Fin.last g) (Fin.last k) fun l =>
    iff_of_true (e l).2 l.2]

/-- An extension fixes the boundary word exactly when the automorphism of the subsurface does. -/
theorem stabilise_mem_iff (φ : MulAut (FreeGroup (Fin k × Fin 2))) :
    stabilise e φ ∈ BoundaryAut g ↔ φ ∈ BoundaryAut k := by
  obtain ⟨q, hq, h⟩ := exists_surfaceWord_eq e
  have hinj : Function.Injective (FreeGroup.map (Prod.map e (id : Fin 2 → Fin 2))) :=
    FreeGroup.map_injective (e.injective.prodMap Function.injective_id)
  rw [BoundaryAut, BoundaryAut, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    MulAut.smul_def, MulAut.smul_def, h, map_mul, hq, stabilise_map, mul_right_inj, hinj.eq_iff]

/-- The extension on a generator of a handle that is not chosen, in terms of the product `p` of the
commutators of the chosen handles before it. -/
theorem stabilise_of_notMem (φ : MulAut (FreeGroup (Fin k × Fin 2))) {i : Fin g}
    (hi : i ∉ Set.range e) (t : Fin 2) {p : FreeGroup (Fin k × Fin 2)}
    (hp : p = Fin.partialProd (Function.extend e (fun j =>
      ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) 1) i.castSucc) :
    stabilise e φ (FreeGroup.of (i, t)) = FreeGroup.map (Prod.map e id) ((φ p)⁻¹ * p) *
      FreeGroup.of (i, t) * (FreeGroup.map (Prod.map e id) ((φ p)⁻¹ * p))⁻¹ := by
  subst hp
  exact FreeGroup.lift_apply_of.trans (extendFreeImage_of_notMem _ _ φ
    fun ⟨x, hx⟩ => hi ⟨x.1, congrArg Prod.fst hx⟩)

/-- The extension along the composite of two inclusions of subsurfaces. -/
theorem stabilise_trans {m : ℕ} (e' : Fin g ↪o Fin m) (φ : MulAut (FreeGroup (Fin k × Fin 2))) :
    stabilise (e.trans e') φ = stabilise e' (stabilise e φ) := by
  have hmap : ∀ w : FreeGroup (Fin k × Fin 2), FreeGroup.map (Prod.map (e.trans e') id) w =
      FreeGroup.map (Prod.map e' id) (FreeGroup.map (Prod.map e id) w) := fun w =>
    (FreeGroup.map.comp (Prod.map e id) (Prod.map e' id) w).symm
  have hext : ∀ c : Fin k → FreeGroup (Fin k × Fin 2),
      Function.extend (e.trans e') c 1 = Function.extend e' (Function.extend e c 1) 1 := by
    refine fun c => funext fun i => ?_
    by_cases hi : i ∈ Set.range e'
    · obtain ⟨j, rfl⟩ := hi
      rw [e'.injective.extend_apply]
      by_cases hj : j ∈ Set.range e
      · obtain ⟨l, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact (e.trans e').injective.extend_apply c 1 l
      · rw [Function.extend_apply' _ _ _ hj]
        exact Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => hj ⟨l, e'.injective hl⟩
    · rw [Function.extend_apply' _ _ _ hi]
      exact Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => hi ⟨e l, hl⟩
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun ⟨i, t⟩ => ?_)
  change stabilise (e.trans e') φ (FreeGroup.of (i, t)) =
    stabilise e' (stabilise e φ) (FreeGroup.of (i, t))
  by_cases hi : i ∈ Set.range e'
  · obtain ⟨j, rfl⟩ := hi
    have h1 := stabilise_map e' (stabilise e φ) (FreeGroup.of (j, t))
    rw [FreeGroup.map.of] at h1
    refine Eq.trans ?_ h1.symm
    by_cases hj : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hj
      have h2 := stabilise_map e φ (FreeGroup.of (l, t))
      have h3 := stabilise_map (e.trans e') φ (FreeGroup.of (l, t))
      rw [FreeGroup.map.of] at h2 h3
      exact h3.trans ((hmap _).trans (congrArg _ h2.symm))
    · rw [stabilise_of_notMem e φ hj t rfl, stabilise_of_notMem (e.trans e') φ
        (fun ⟨l, hl⟩ => hj ⟨l, e'.injective hl⟩) t (((congrArg (fun f => Fin.partialProd f _)
          (hext _)).trans (partialProd_extend e' _ _ j.castSucc fun l => e'.lt_iff_lt)).symm), hmap]
      simp only [map_mul, map_inv, FreeGroup.map.of]
      rfl
  · obtain ⟨j, hj⟩ := exists_forall_lt_iff e' i.castSucc
    obtain ⟨q, hq, h⟩ := exists_partialProd_eq e j
    rw [stabilise_of_notMem e' _ hi t (partialProd_extend e' _ _ j hj).symm, h,
      stabilise_of_notMem (e.trans e') φ (fun ⟨l, hl⟩ => hi ⟨e l, hl⟩) t (((congrArg (fun f =>
        Fin.partialProd f _) (hext _)).trans (partialProd_extend e' _ _ j hj)).symm), hmap,
      map_mul (stabilise e φ), hq, stabilise_map]
    simp only [map_mul, map_inv, mul_inv_rev]
    group

/-- The extension of an element of the Torelli group lies in the Torelli group. -/
theorem stabilise_mem_torelli {φ : MulAut (FreeGroup (Fin k × Fin 2))} (hφ : φ ∈ torelli k) :
    stabilise e φ ∈ torelli g := by
  refine ⟨(stabilise_mem_iff e φ).2 hφ.1, fun x => ?_⟩
  have key : ∀ b, Abelianization.of (stabilise e φ (FreeGroup.of b)) =
      Abelianization.of (FreeGroup.of b) := by
    intro b
    by_cases hb : b ∈ Set.range (Prod.map e (id : Fin 2 → Fin 2))
    · obtain ⟨a, rfl⟩ := hb
      have h1 := stabilise_map e φ (FreeGroup.of a)
      rw [FreeGroup.map.of] at h1
      rw [h1]
      have h2 := congrArg (Abelianization.map (FreeGroup.map (Prod.map e (id : Fin 2 → Fin 2))))
        (hφ.2 (FreeGroup.of a))
      rwa [Abelianization.map_of, Abelianization.map_of, FreeGroup.map.of] at h2
    · obtain ⟨i, t⟩ := b
      rw [stabilise_of_notMem e φ (fun ⟨j, hj⟩ => hb ⟨(j, t), Prod.ext hj rfl⟩) t rfl]
      simp only [map_mul, map_inv, mul_inv_cancel_comm]
  exact DFunLike.congr_fun (FreeGroup.ext_hom (Abelianization.of.comp (stabilise e φ).toMonoidHom)
    Abelianization.of key) x

end BoundaryAut

end Published3
