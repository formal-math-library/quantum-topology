import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledRelations

/-!
# Renamed circles and split components in a filled arc diagram

If the cobordisms in the holes differ from others by an injective renaming of the circles of their
targets, with further components on the circles that are left over, then so do the cobordisms of
the filled diagram. This covers renaming cylinders, births and punctured tori on new circles.
-/

namespace Canon.BarNatan

open ComponentData

variable {A : Type*} [DecidableEq A]

/-- Components that share no atom with anything are not changed by gluing. -/
theorem amalgamate_add_of_separate (P X : Multiset (ComponentData A))
    (h : ∀ p ∈ P, ∀ a ∈ p.boundary, (P + X).countP (fun q => a ∈ q.boundary) ≤ 1) :
    amalgamate (P + X) = P + amalgamate X := by
  induction P using Multiset.induction with
  | empty => simp
  | cons p P ih =>
    have ih' := ih fun q hq a ha => (Multiset.countP_le_of_le _ (by
      rw [Multiset.cons_add]; exact Multiset.le_cons_self _ _)).trans
        (h q (Multiset.mem_cons_of_mem hq) a ha)
    have hno : ∀ q ∈ P + amalgamate X, ¬ Meets p q := by
      intro q hq hpq
      obtain ⟨a, ha, haq⟩ := meets_iff.1 hpq
      obtain ⟨r, hr, har⟩ : ∃ r ∈ P + X, a ∈ r.boundary := by
        rcases Multiset.mem_add.1 hq with hq | hq
        · exact ⟨q, Multiset.mem_add.2 (.inl hq), haq⟩
        · obtain ⟨r, hr, har⟩ := exists_mem_amalgamate_iff.1 ⟨q, hq, haq⟩
          exact ⟨r, Multiset.mem_add.2 (.inr hr), har⟩
      have h' := h p (Multiset.mem_cons_self _ _) a ha
      rw [Multiset.cons_add, Multiset.countP_cons, if_pos ha] at h'
      have := Multiset.countP_pos_of_mem (p := fun q => a ∈ q.boundary) hr har
      omega
    have hcons : amalgamate (p ::ₘ (P + X)) = insertComponent p (amalgamate (P + X)) := by
      simp [amalgamate]
    rw [Multiset.cons_add, hcons, ih', insertComponent, Multiset.filter_eq_nil.2 hno,
      Multiset.filter_eq_self.2 hno]
    simp

end Canon.BarNatan

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T T' : ∀ i, Smoothing (k i)}

theorem holePairing_congr (hm : ∀ i, (T' i).matching = (T i).matching) :
    holePairing T' = holePairing T := by
  funext i
  refine Equiv.ext fun x => ?_
  rcases x with x | x
  · exact x.elim0
  · exact congrArg inr (Cobordism.arc_eq_of_matching (hm i) x)

/-- Smoothings with the same arcs form the same loops. -/
def holeLoopEquiv (hm : ∀ i, (T' i).matching = (T i).matching) : D.HoleLoop T ≃ D.HoleLoop T' :=
  Equiv.subtypeEquivRight fun C =>
    iff_of_eq (congrArg (fun e => C ∈ D.loops e) (holePairing_congr hm).symm)

/-- A loop keeps its points. -/
theorem holeLoopEquiv_val (hm : ∀ i, (T' i).matching = (T i).matching) (C : D.HoleLoop T) :
    (D.holeLoopEquiv hm C).1 = C.1 :=
  Equiv.subtypeEquivRight_apply_coe _ C

/-- The circles of a filled diagram, renamed hole by hole. -/
def circleMap (g : ∀ i, (T i).Circle → (T' i).Circle)
    (hm : ∀ i, (T' i).matching = (T i).matching) :
    (D.fillSmoothing T).Circle → (D.fillSmoothing T').Circle :=
  Sum.map (Sigma.map id g) (Sum.map (D.holeLoopEquiv hm) id)

theorem circleMap_injective {g : ∀ i, (T i).Circle → (T' i).Circle}
    {hm : ∀ i, (T' i).matching = (T i).matching} (hg : ∀ i, Function.Injective (g i)) :
    Function.Injective (D.circleMap g hm) :=
  (Function.injective_id.sigma_map hg).sumMap
    ((D.holeLoopEquiv hm).injective.sumMap Function.injective_id)

/-- The atoms of a hole among those of the filled diagram, for atoms that are circles. -/
def targetCircle (i : Fin d) (c : (T' i).Circle) :
    Atom (D.fillSmoothing S) (D.fillSmoothing T') :=
  inr (inl (inl ⟨i, c⟩))

/-- The joining pieces of a renamed target are the renamed joining pieces. -/
theorem joiningPieces_circleMap (g : ∀ i, (T i).Circle → (T' i).Circle)
    (hm : ∀ i, (T' i).matching = (T i).matching) :
    D.joiningPieces S T' = (D.joiningPieces S T).map (ComponentData.map (Sum.map
      (atomMap (S := D.fillSmoothing S) (T := D.fillSmoothing T') id (D.circleMap g hm) id)
      id)) := by
  have hpt : ∀ x, Sum.map
      (atomMap (S := D.fillSmoothing S) (T := D.fillSmoothing T') id (D.circleMap g hm) id) id
        (D.pointLabel S T x) = D.pointLabel S T' x := by
    rintro (x | x) <;> rfl
  simp only [joiningPieces, Multiset.map_add, Multiset.map_map]
  congr 1
  · congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ => ComponentData.ext ?_ rfl rfl
      simp only [Function.comp_apply, map_boundary, Finset.image_image]
      exact Finset.image_congr fun x _ => (hpt x).symm
    · refine Multiset.map_congr rfl fun C _ => ComponentData.ext ?_ rfl rfl
      simp only [Function.comp_apply, map_boundary, Finset.image_insert, Finset.image_image]
      exact congrArg (insert _) (Finset.image_congr fun x _ => (hpt x).symm)
  · rw [← Multiset.map_univ_val_equiv (D.holeLoopEquiv hm), Multiset.map_map]
    refine Multiset.map_congr rfl fun C _ => ?_
    simp only [Function.comp_apply, ComponentData.map, Finset.image_insert, Finset.image_image,
      D.holeLoopEquiv_val hm C]
    simp only [Function.comp_def, Sum.map_inl, atomMap, circleMap, Sum.map_inr]
    simp only [atomMap, circleMap] at hpt
    simp only [hpt]

/-- Filling respects injective renamings of target circles with components split off on the
circles left over. -/
theorem fillCobordism_components_circleMap (f : ∀ i, Cobordism (S i) (T i))
    (f' : ∀ i, Cobordism (S i) (T' i)) (g : ∀ i, (T i).Circle → (T' i).Circle)
    (hm : ∀ i, (T' i).matching = (T i).matching) (hg : ∀ i, Function.Injective (g i))
    (P : ∀ i, Multiset (ComponentData (T' i).Circle))
    (hP : ∀ i, ∀ p ∈ P i, ∀ c ∈ p.boundary, c ∉ Set.range (g i))
    (hf : ∀ i, (f' i).components =
      (f i).components.map (ComponentData.map (atomMap (S := S i) (T := T' i) id (g i) id)) +
        (P i).map (ComponentData.map fun c => inr (inl c))) :
    (D.fillCobordism f').components =
      (D.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := D.fillSmoothing S) (T := D.fillSmoothing T') id (D.circleMap g hm) id)) +
        Finset.univ.val.bind fun i => (P i).map (ComponentData.map (D.targetCircle i)) := by
  classical
  let α : Atom (D.fillSmoothing S) (D.fillSmoothing T) →
      Atom (D.fillSmoothing S) (D.fillSmoothing T') := atomMap id (D.circleMap g hm) id
  let ψ : D.FillLabel S T → D.FillLabel S T' := Sum.map α id
  have hα : Function.Injective α :=
    Function.injective_id.sumMap ((D.circleMap_injective hg).sumMap Function.injective_id)
  have hψ : Function.Injective ψ := hα.sumMap Function.injective_id
  let X := D.holePieces S T (fun i => (f i).components) + D.joiningPieces S T
  let Z : Multiset (ComponentData (D.FillLabel S T')) :=
    Finset.univ.val.bind fun i => (P i).map (ComponentData.map fun c => inl (D.targetCircle i c))
  have hX : D.holePieces S T' (fun i => (f' i).components) + D.joiningPieces S T' =
      Z + X.map (ComponentData.map ψ) := by
    have hhole : D.holePieces S T' (fun i => (f' i).components) =
        (D.holePieces S T fun i => (f i).components).map (ComponentData.map ψ) + Z := by
      simp only [holePieces, Z, Multiset.map_bind, ← Multiset.bind_add]
      refine Multiset.bind_congr fun i _ => ?_
      rw [hf i, Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      congr 1 <;> refine Multiset.map_congr rfl fun p _ => ?_ <;>
        simp only [Function.comp_apply, ComponentData.map_map]
      · exact congrArg (fun F => p.map F) (funext fun a => by rcases a with c | c | x <;> rfl)
      · rfl
    rw [hhole, D.joiningPieces_circleMap g hm, Multiset.map_add]
    abel
  -- a split off circle lies in no other piece
  have hsep : ∀ p ∈ Z, ∀ a ∈ p.boundary,
      (Z + X.map (ComponentData.map ψ)).countP (fun q => a ∈ q.boundary) ≤ 1 := by
    intro p hp a ha
    obtain ⟨i, -, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    have hout : ∀ b : D.FillLabel S T, ψ b ≠ inl (D.targetCircle i c) := by
      rintro ((x | (⟨j, x⟩ | x) | x) | x) e
      all_goals
        simp only [ψ, α, targetCircle, circleMap, atomMap, Sum.map_inl, Sum.map_inr, Sigma.map,
          id_eq, reduceCtorEq, inl.injEq, inr.injEq, Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact hP _ p hp' c hc ⟨x, eq_of_heq e⟩
    rw [← hX]
    refine Eq.le ?_
    have hjoin : (D.joiningPieces S T').countP
        (fun q => inl (D.targetCircle i c) ∈ q.boundary) = 0 := by
      rw [D.joiningPieces_circleMap g hm, Multiset.countP_eq_zero]
      intro q hq hqc
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hqc
      exact hout b hb
    rw [Multiset.countP_add, hjoin, add_zero, D.holePieces_eq, Multiset.countP_map,
        ← Multiset.countP_eq_card_filter]
    exact D.countP_holeFamily f' i (inr (inl c))
  rw [fillCobordism_components, fillComponents, hX, amalgamate_add_of_separate Z _ hsep,
    amalgamate_map_of_forall ψ (fun Q _ Q' _ a ha b _ e => hψ e ▸ ha), Multiset.map_add,
    fillCobordism_components, fillComponents, Multiset.map_map, Multiset.map_map, add_comm]
  congr 1
  · refine Multiset.map_congr rfl fun p _ =>
      (map_comap_of_pullback inl (g := α) (h := ψ) (f' := inl) (fun _ => rfl) ?_ p).symm
    rintro (c | c) b e <;> cases e
    exact ⟨c, rfl, rfl⟩
  · simp only [Z, Multiset.map_bind, Multiset.map_map]
    refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply]
    exact (congrArg (comap inl) (ComponentData.map_map (D.targetCircle i) inl p).symm).trans
      (comap_map _ inl_injective)

/-- The circles of a filled diagram, renamed hole by hole by bijections. -/
def circleEquiv (ε : ∀ i, (S i).Circle ≃ (T i).Circle)
    (hm : ∀ i, (T i).matching = (S i).matching) :
    (D.fillSmoothing S).Circle ≃ (D.fillSmoothing T).Circle :=
  (Equiv.sigmaCongrRight ε).sumCongr ((D.holeLoopEquiv hm).sumCongr (Equiv.refl _))

theorem fillSmoothing_matching_eq (hm : ∀ i, (T i).matching = (S i).matching) :
    (D.fillSmoothing T).matching = (D.fillSmoothing S).matching := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with x | o
  · exact x.elim0
  · show inr (D.rimEnd T o) = inr (D.rimEnd S o)
    simp only [rimEnd, holePairing_congr hm]

/-- Filling renaming cylinders gives renaming cylinders. -/
theorem fillCobordism_relabel (ε : ∀ i, (S i).Circle ≃ (T i).Circle)
    (hm : ∀ i, (T i).matching = (S i).matching) :
    D.fillCobordism (fun i => Cobordism.relabel (ε i) (hm i)) =
      Cobordism.relabel (D.circleEquiv ε hm) (D.fillSmoothing_matching_eq hm) := by
  refine Cobordism.ext ?_
  rw [D.fillCobordism_components_circleMap (fun i => Cobordism.id (S i)) _ (fun i => ε i) hm
    (fun i => (ε i).injective) (fun _ => 0) (fun _ p hp => absurd hp (Multiset.notMem_zero p))
    (fun i => by rw [Cobordism.relabel_components, Multiset.map_zero, add_zero]; rfl),
    fillCobordism_id, Cobordism.relabel_components]
  simp only [Multiset.map_zero, Multiset.bind_zero, add_zero]
  rfl

end Canon.ArcCode
