import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SingletonPieces
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramCobordism

/-!
# A cobordism from nothing stacked on a filled diagram

A cobordism from nothing to a filled diagram without rim, stacked on cobordisms in the holes, is
glued from all the pieces at once. If a map of the labels is constant on pieces and on glued
labels only, the result is read on the images.

## Main results

* `Canon.ArcCode.comp_fillCobordism_components`: the pieces glued at once;
* `Canon.BarNatan.amalgamate_constant_add`, `Canon.ArcCode.joiningPieces_constant`: pieces
  constant along a map of labels.
-/

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype A]

/-- Pieces on which a map of labels is constant only change the degrees of a family whose images
have each value once, provided that the map identifies only glued labels. -/
theorem amalgamate_constant_add (ν : A → N) {Z F : Multiset (ComponentData A)}
    (hglue : ∀ a b, ν a = ν b → GluedTogether (Z + F) a b)
    (hZ : ∀ z ∈ Z, ∃ v, z.boundary.image ν = {v})
    (hF : ∀ v, F.countP (fun p => v ∈ p.boundary.image ν) = 1) :
    amalgamate (Z + F) = F.map fun p => comap ν ⟨p.boundary.image ν,
      p.degree + ((Z.filter fun z => z.boundary.image ν ⊆ p.boundary.image ν).map (·.degree)).sum,
      p.dots + ((Z.filter fun z => z.boundary.image ν ⊆ p.boundary.image ν).map (·.dots)).sum⟩ := by
  rw [amalgamate_eq_comap_map ν hglue, Multiset.map_add,
    amalgamate_singletons_add (fun v => ?_) fun z hz => ?_, Multiset.map_map, Multiset.map_map]
  · refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, Multiset.filter_map, Multiset.map_map, Function.comp_def,
      map_boundary, map_degree, map_dots]
    congr!
  · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    exact hF v
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact hZ w hw

end Canon.BarNatan

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} (D : ArcCode k 0) {S T : ∀ i, Smoothing (k i)}

/-- A label of a cobordism from nothing to the lower filling, among the labels glued. -/
def cupLabel : Atom Smoothing.empty (D.fillSmoothing S) → D.FillLabel S T :=
  Sum.elim (fun c : Fin 0 => c.elim0) (Sum.elim (fun c => inl (inl c)) fun i => i.elim0)

/-- A label of a cobordism from nothing to the upper filling, among the labels glued. -/
def capLabel : Atom Smoothing.empty (D.fillSmoothing T) → D.FillLabel S T :=
  Sum.elim (fun c : Fin 0 => c.elim0) (Sum.elim (fun c => inl (inr (inl c))) fun i => i.elim0)

/-- Stacked on cobordisms in the holes, a cobordism from nothing is glued with all their pieces. -/
theorem comp_fillCobordism_components (g : Cobordism Smoothing.empty (D.fillSmoothing S))
    (f : ∀ i, Cobordism (S i) (T i)) :
    (g.comp (D.fillCobordism f)).components =
      (amalgamate (g.components.map (ComponentData.map (D.cupLabel (T := T))) +
        D.gluingPieces f)).map (comap (D.capLabel (S := S))) := by
  let φ : Smoothing.empty.Circle ⊕ ((D.fillSmoothing S).Circle ⊕
      ((D.fillSmoothing T).Circle ⊕ Fin 0)) → D.FillLabel S T :=
    Sum.elim (fun c : Fin 0 => c.elim0) inl
  have hup : ∀ Q : ComponentData (D.FillLabel S T),
      (Q.comap inl).map Cobordism.upperIncl = Q.comap φ := fun Q => by
    refine ComponentData.ext (Finset.ext fun x => ?_) rfl rfl
    rcases x with x | x
    · exact x.elim0
    · simp only [map_boundary, Finset.mem_image, mem_comap_boundary, Cobordism.upperIncl]
      exact ⟨fun ⟨a, ha, e⟩ => inr_injective e ▸ ha, fun h => ⟨x, h, rfl⟩⟩
  have hlow : ∀ p : ComponentData (Atom Smoothing.empty (D.fillSmoothing S)),
      p.map Cobordism.lowerIncl = (p.map (D.cupLabel (T := T))).comap φ := fun p => by
    refine ComponentData.ext (Finset.ext fun x => ?_) rfl rfl
    simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases a with a | a | a
      exacts [a.elim0, ⟨_, ha, rfl⟩, a.elim0]
    · rintro ⟨a, ha, e⟩
      rcases a with a | a | a
      · exact a.elim0
      · rcases x with x | x
        · exact x.elim0
        · exact ⟨_, ha, congrArg inr (inl_injective e)⟩
      · exact a.elim0
  rw [Cobordism.comp_components, fillCobordism_components, fillComponents,
    Cobordism.compComponents, Multiset.map_map,
    Multiset.map_congr rfl (fun p _ => hlow p),
    Multiset.map_congr rfl (fun Q _ => (Function.comp_apply.trans (hup Q))),
    show (fun p => comap φ (map D.cupLabel p)) = comap φ ∘ map D.cupLabel from rfl,
    ← Multiset.map_map (comap φ), ← Multiset.map_add, amalgamate_map_comap_of_forgotten,
    Multiset.map_map, add_comm, amalgamate_amalgamate_add, add_comm]
  · exact Multiset.map_congr rfl fun Q _ => ComponentData.ext
      (Finset.ext fun x => by rcases x with x | x | x <;> first | exact x.elim0 | simp [φ, capLabel,
        Cobordism.outerIncl]) rfl rfl
  · intro a ha
    rw [Multiset.countP_add, Multiset.countP_eq_zero.2 fun q hq haq => ha ?_, zero_add]
    · exact isSeparated_amalgamate _ a
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 haq
    rcases x with x | x | x
    exacts [x.elim0, ⟨inr (inl x), rfl⟩, x.elim0]

/-- A map of labels that follows a function of the points along arcs and loops and agrees at both
ends of each closed arc has one value on each piece that the diagram adds, which has no degree or
dots. -/
theorem joiningPieces_constant {V : Type*} [DecidableEq V] (ν : D.FillLabel S T → V)
    (φ : Point k 0 → V) (hpt : ∀ x, ν (D.pointLabel S T x) = φ x)
    (harc : ∀ x, φ (D.arc x) = φ x)
    (hfree : ∀ c, ν (inl (inr (inl (inr (inr c))))) = ν (inl (inl (inr (inr c)))))
    (hS : ∀ C, ∀ x ∈ D.loopPoints S C, ν (inl (inl (inr (inl C)))) = φ x)
    (hT : ∀ C, ∀ x ∈ D.loopPoints T C, ν (inl (inr (inl (inr (inl C))))) = φ x)
    {z : ComponentData (D.FillLabel S T)} (hz : z ∈ D.joiningPieces S T) :
    z.degree = 0 ∧ z.dots = 0 ∧ ∃ v, z.boundary.image ν = {v} := by
  suffices (z.degree = 0 ∧ z.dots = 0) ∧ z.boundary.Nonempty ∧ ∃ v, ∀ a ∈ z.boundary, ν a = v by
    obtain ⟨⟨h, h'⟩, ⟨a, ha⟩, v, hv⟩ := this
    exact ⟨h, h', v, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_image.2 ⟨a, ha, hv a ha⟩, fun w hw => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
        exact hv b hb⟩⟩
  rcases D.mem_joiningPieces.1 hz with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
  · refine ⟨⟨rfl, rfl⟩, Finset.Nonempty.image ⟨x, Finset.mem_insert_self _ _⟩ _, φ x,
      fun a ha => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    rw [hpt]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    · rw [Finset.mem_singleton.1 hy, harc]
  · refine ⟨⟨rfl, rfl⟩, Finset.insert_nonempty _ _, ν (inl (inl (inr (inr c)))), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · rw [Finset.mem_singleton.1 ha, hfree]
  · refine ⟨⟨rfl, rfl⟩, Finset.insert_nonempty _ _, ν (inl (inl (inr (inl C)))), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      exact (hpt y).trans (hS C y hy).symm
  · refine ⟨⟨rfl, rfl⟩, Finset.insert_nonempty _ _, ν (inl (inr (inl (inr (inl C))))),
      fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      exact (hpt y).trans (hT C y hy).symm

variable {X : Multiset (ComponentData (D.FillLabel S T))}

theorem gluedTogether_loop_left (hX : D.joiningPieces S T ≤ X) {C : D.HoleLoop S}
    {x : Point k 0} (hx : x ∈ D.loopPoints S C) :
    GluedTogether X (inl (inl (inr (inl C)))) (D.pointLabel S T x) :=
  .of_mem (Multiset.mem_of_le hX (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))))
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

theorem gluedTogether_loop_right (hX : D.joiningPieces S T ≤ X) {C : D.HoleLoop T}
    {x : Point k 0} (hx : x ∈ D.loopPoints T C) :
    GluedTogether X (inl (inr (inl (inr (inl C))))) (D.pointLabel S T x) :=
  .of_mem (Multiset.mem_of_le hX (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))))
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

theorem gluedTogether_free (hX : D.joiningPieces S T ≤ X) (c : Fin D.numFreeCircles) :
    GluedTogether X (inl (inl (inr (inr c)))) (inl (inr (inl (inr (inr c))))) :=
  .of_mem (Multiset.mem_of_le hX (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem gluedTogether_arc (hX : D.joiningPieces S T ≤ X) (x : Point k 0) :
    GluedTogether X (D.pointLabel S T x) (D.pointLabel S T (D.arc x)) :=
  .of_mem (Multiset.mem_of_le hX (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))) (by simp) (by simp)

end Canon.ArcCode
