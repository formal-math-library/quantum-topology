/-
Classes of representations of a surface group as conjugation orbits of tuples.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.HomChart
import Canon.Lemmas.WittenVolume.OrbitMass

/-!
# Classes of representations as orbits of tuples

For a group isomorphic to a surface group the classes of representations in a compact group are
the closed set of conjugation orbits of the tuples with product of commutators `1`.  In a compact
group with finite centre and without small subgroups the tuples with centraliser equal to the
centre form an open set.

## Main results

* `WittenVolume.isOpen_setOf_centralizer_le_center`
* `Goldman.isClosedEmbedding_toOrbit`, `Goldman.range_toOrbit`
* `Goldman.mem_centralLocus_iff_genTuple`, `Goldman.isOpen_centralLocus`
-/

open Filter Topology WittenVolume

noncomputable section

namespace WittenVolume

/-- In a compact group with finite centre and without small subgroups, the families with
centraliser equal to the centre form an open set. -/
theorem isOpen_setOf_centralizer_le_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Finite (Subgroup.center G)]
    (hns : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) {I : Type*} :
    IsOpen {x : I → G | ∀ k, (∀ i, k * x i = x i * k) → k ∈ Subgroup.center G} := by
  obtain ⟨U, hU, hns⟩ := hns
  set Z : Set G := (Subgroup.center G : Set G) with hZdef
  have hP : (Z \ {1})ᶜ ∈ 𝓝 (1 : G) :=
    ((Set.toFinite Z).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have hev : ∀ᶠ q : G × G × G in 𝓝 (1, 1, 1),
      (q.1 * q.2.1 * q.2.2⁻¹ ∈ (Z \ {1})ᶜ ∧ q.1⁻¹ * q.2.2⁻¹ ∈ (Z \ {1})ᶜ) ∧ q.1 ∈ U :=
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually hP).and
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually hP) |>.and
        ((continuous_fst.tendsto' _ _ rfl).eventually hU)
  obtain ⟨W₁, hW₁, W₂₃, hW₂₃, hW⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨W₂, hW₂, W₃, hW₃, hW'⟩ := mem_nhds_prod_iff.1 hW₂₃
  obtain ⟨W, hWsub, hWo, hW1⟩ := mem_nhds_iff.1 (inter_mem hW₁ (inter_mem hW₂ hW₃))
  have hsmall : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      ((a * b * c⁻¹ ∈ Z → a * b = c) ∧ (a⁻¹ * c⁻¹ ∈ Z → a⁻¹ = c)) ∧ a ∈ U := fun a ha b hb c hc =>
    have h := hW (Set.mk_mem_prod (hWsub ha).1
      (hW' (Set.mk_mem_prod (hWsub hb).2.1 (hWsub hc).2.2)))
    ⟨⟨fun hz => by_contra fun hne => h.1.1 ⟨hz, fun h1 => hne (mul_inv_eq_one.1 h1)⟩,
      fun hz => by_contra fun hne => h.1.2 ⟨hz, fun h1 => hne (mul_inv_eq_one.1 h1)⟩⟩, h.2⟩
  set C := {q : (I → G) × G | ∀ i, q.2 * q.1 i = q.1 i * q.2} with hC
  have hCc : IsClosed C := by
    simp only [hC, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  set K : Set G := (⋃ z ∈ Z, (fun y => z * y) '' W)ᶜ with hK
  have hKc : IsCompact K := (IsOpen.isClosed_compl (isOpen_biUnion fun z _ =>
    (Homeomorph.mulLeft z).isOpenMap _ hWo)).isCompact
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxK : ∀ k ∈ K, ¬ ∀ i, k * x i = x i * k := by
    intro k hk h
    exact hk (Set.mem_iUnion₂.2 ⟨k, hx k h, 1, hW1, mul_one k⟩)
  obtain ⟨u, v, hu, hv, hxu, hKv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) hKc
    hCc.isOpen_compl (by
      rintro ⟨y, k⟩ ⟨hy, hk⟩
      cases Set.mem_singleton_iff.1 hy
      exact hxK k hk)
  refine mem_of_superset (hu.mem_nhds (hxu rfl)) fun y hy k hk => ?_
  have hmem : ∀ h : G, (∀ i, Commute h (y i)) →
      ∃ z ∈ Z, ∃ w ∈ W, h = z * w ∧ ∀ i, Commute w (y i) := by
    intro h hh
    have hnK : h ∉ K := fun hhK => huv (Set.mk_mem_prod hy (hKv hhK)) fun i => (hh i).eq
    simp only [hK, Set.mem_compl_iff, not_not, Set.mem_iUnion₂] at hnK
    obtain ⟨z, hz, w, hw, rfl⟩ := hnK
    refine ⟨z, hz, w, hw, rfl, fun i => ?_⟩
    have hz' : Commute z⁻¹ (y i) :=
      (Commute.inv_left (Subgroup.mem_center_iff.1 hz (y i)).symm)
    simpa using hz'.mul_left (hh i)
  let H : Subgroup G :=
    { carrier := {w | w ∈ W ∧ ∀ i, Commute w (y i)}
      one_mem' := ⟨hW1, fun i => Commute.one_left _⟩
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, fun i => (ha.2 i).mul_left (hb.2 i)⟩
        obtain ⟨z, hz, w, hw, hzw, -⟩ := hmem _ fun i => (ha.2 i).mul_left (hb.2 i)
        have h := (hsmall a ha.1 b hb.1 w hw).1.1 (by rw [hzw, mul_inv_cancel_right]; exact hz)
        rwa [h]
      inv_mem' := fun {a} ha => by
        refine ⟨?_, fun i => (ha.2 i).inv_left⟩
        obtain ⟨z, hz, w, hw, hzw, -⟩ := hmem _ fun i => (ha.2 i).inv_left
        have h := (hsmall a ha.1 a ha.1 w hw).1.2 (by rw [hzw, mul_inv_cancel_right]; exact hz)
        rwa [h] }
  have hH : H = ⊥ := hns H fun w hw => (hsmall w hw.1 w hw.1 w hw.1).2
  obtain ⟨z, hz, w, hw, rfl, hwc⟩ := hmem k hk
  have hw1 : w ∈ H := ⟨hw, hwc⟩
  rw [hH, Subgroup.mem_bot] at hw1
  rw [hw1, mul_one]
  exact hz

end WittenVolume

namespace Goldman

variable {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) {G : Type*} [Group G]

/-- The values of a representation at the generators, as a tuple. -/
def genTuple (φ : π →* G) (p : Fin g × Fin 2) : G :=
  genValues e φ (![Sum.inl p.1, Sum.inr p.1] p.2)

/-- The values at the generators satisfy the relation. -/
theorem relator_genTuple (φ : π →* G) : relator (genTuple e φ) g = 1 := by
  have h := lift_genValues_freeRelator e φ
  rw [freeRelator, map_commutatorPrefix] at h
  simp [commutatorPrefix, commutatorElement_def] at h
  exact h

/-- A tuple with product of commutators `1` consists of the values of a representation. -/
theorem exists_genTuple_eq (x : Fin g × Fin 2 → G) (hx : relator x g = 1) :
    ∃ φ : π →* G, genTuple e φ = x := by
  refine ⟨homOfValues e (Sum.elim (fun j => x (j, 0)) fun j => x (j, 1)) ?_, ?_⟩
  · rw [freeRelator, map_commutatorPrefix]
    simp [commutatorPrefix, commutatorElement_def]
    exact hx
  · funext p
    obtain ⟨j, i⟩ := p
    fin_cases i <;> simp [genTuple]

/-- A representation is known from its values at the generators. -/
theorem genTuple_injective : Function.Injective (genTuple e : (π →* G) → Fin g × Fin 2 → G) :=
  fun φ ψ h => genValues_injective e <| funext <| by
    rintro (j | j)
    exacts [congrFun h (j, 0), congrFun h (j, 1)]

/-- The orbit of the values at the generators of a class of representations. -/
def toOrbit : CharacterVariety.HomConj π G → ConjOrbits (Fin g × Fin 2) G :=
  Quotient.lift (fun φ => conjOrbit (genTuple e φ)) fun φ ψ h => by
    obtain ⟨k, rfl⟩ := h
    exact Quotient.sound ⟨k, rfl⟩

/-- The orbit of a class. -/
theorem toOrbit_mk (φ : π →* G) :
    toOrbit e (CharacterVariety.HomConj.mk φ) = conjOrbit (genTuple e φ) :=
  rfl

/-- The image of the classes. -/
theorem range_toOrbit :
    Set.range (toOrbit (G := G) e) = conjOrbit '' {x | relator x g = 1} := by
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    induction c using Quotient.inductionOn with | _ φ => ?_
    exact ⟨_, relator_genTuple e φ, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨φ, rfl⟩ := exists_genTuple_eq e x hx
    exact ⟨CharacterVariety.HomConj.mk φ, rfl⟩

/-- The centraliser of a representation is that of its values at the generators. -/
theorem mem_centralLocus_iff_genTuple (φ : π →* G) :
    φ ∈ centralLocus π G ↔
      ∀ k, (∀ p, k * genTuple e φ p = genTuple e φ p * k) → k ∈ Subgroup.center G := by
  refine forall_congr' fun k => imp_congr_left ?_
  rw [← (genTuple_injective e).eq_iff, funext_iff]
  exact forall_congr' fun p => mul_inv_eq_iff_eq_mul

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The values at the generators give the topology of the representations. -/
theorem isInducing_genTuple :
    @IsInducing _ _ (homTopology π G) _ (genTuple e : (π →* G) → Fin g × Fin 2 → G) := by
  let _ := homTopology π G
  have h1 := isInducing_genValues (G := G) e
  have hc : Continuous fun (y : Fin g ⊕ Fin g → G) (p : Fin g × Fin 2) =>
      y (![Sum.inl p.1, Sum.inr p.1] p.2) := continuous_pi fun p => continuous_apply _
  have hd : Continuous fun (x : Fin g × Fin 2 → G) (s : Fin g ⊕ Fin g) =>
      x (Sum.elim (fun j => (j, (0 : Fin 2))) (fun j => (j, 1)) s) :=
    continuous_pi fun s => continuous_apply _
  refine IsInducing.of_comp (hc.comp h1.continuous) hd ?_
  convert h1 using 1
  funext φ s
  rcases s with j | j <;> rfl

variable [T2Space G]

/-- The classes of representations are a closed subspace of the orbit space. -/
theorem isClosedEmbedding_toOrbit [CompactSpace G] :
    @IsClosedEmbedding _ _ (homConjTopology π G) _ (toOrbit e) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  have hemb : IsClosedEmbedding (genTuple e : (π →* G) → Fin g × Fin 2 → G) := by
    refine ⟨⟨isInducing_genTuple e, genTuple_injective e⟩, ?_⟩
    have : Set.range (genTuple e : (π →* G) → Fin g × Fin 2 → G) = {x | relator x g = 1} :=
      Set.ext fun x => ⟨fun ⟨φ, hφ⟩ => hφ ▸ relator_genTuple e φ, exists_genTuple_eq e x⟩
    rw [this]
    exact isClosed_eq (continuous_relator g) continuous_const
  have : CompactSpace (π →* G) := hemb.compactSpace
  have : CompactSpace (CharacterVariety.HomConj π G) := Quotient.compactSpace
  refine Continuous.isClosedEmbedding
    (continuous_coinduced_dom.2 (continuous_conjOrbit.comp hemb.continuous)) fun c c' h => ?_
  induction c using Quotient.inductionOn with | _ φ => ?_
  induction c' using Quotient.inductionOn with | _ ψ => ?_
  obtain ⟨k, hk⟩ := Quotient.exact h
  exact Quotient.sound ⟨k, (genTuple_injective e (funext fun p => (congrFun hk p).symm))⟩

/-- In a compact group with finite centre and without small subgroups the representations with
centraliser equal to the centre form an open set. -/
theorem isOpen_centralLocus [CompactSpace G] [Finite (Subgroup.center G)]
    (e : π ≃* SurfaceGroup g)
    (hns : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :
    IsOpen[homTopology π G] (centralLocus π G) := by
  let _ := homTopology π G
  convert (isOpen_setOf_centralizer_le_center hns).preimage
    (isInducing_genTuple (G := G) e).continuous
  exact Set.ext (mem_centralLocus_iff_genTuple e)

end Goldman
