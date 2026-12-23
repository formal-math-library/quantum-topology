/-
Bordisms with coloured boundary cut along other intervals.
-/
import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Cutting bordisms with coloured boundary anew

The intervals of a bordism with coloured boundary mark where it is cut.  They may be replaced by
finer ones, and when one of them is the whole segment, moving the others is a path of bordisms.

* `Supplements.IsFinerCut J I`: the intervals `J` are finer than the intervals `I`.
* `Supplements.IsFinerCut.exists_stableBdryTuple`: a bordism may be cut along finer intervals.
* `Supplements.exists_edge_of_whole`: the path.
-/

open CategoryTheory Opposite Bundle HigherBord

namespace Supplements

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d m l : ℕ} {k k' : Fin d → ℕ}

/-- Intervals `J` are **finer** than intervals `I` with the same boxes if the points over an
interval of `J` lie over an interval of `I` of the same direction. -/
structure IsFinerCut (J : ∀ i, IntSimplex (k' i) l) (I : ∀ i, IntSimplex (k i) l) : Prop where
  boxFamily_eq : boxFamily J = boxFamily I
  exists_mem (i : Fin d) (j : Fin (k' i + 1)) (y : (Fin d → ℝ) × ExtSimplex l) :
    y ∈ boxFamily I → (J i).a j y.2 ≤ y.1 i → y.1 i ≤ (J i).b j y.2 →
      ∃ j', (I i).a j' y.2 ≤ y.1 i ∧ y.1 i ≤ (I i).b j' y.2

/-- A structured bordism may be cut along finer intervals. -/
theorem IsFinerCut.exists_strSimplex {r : ℕ} {σ : StrSimplex F E r n d k l}
    {J : ∀ i, IntSimplex (k' i) l} (h : IsFinerCut J σ.I) :
    ∃ τ : StrSimplex F E r n d k' l, τ.I = J ∧ τ.graphInf = σ.graphInf :=
  ⟨{ σ with
      I := J
      subset_box := fun x hx => h.boxFamily_eq ▸ σ.subset_box x hx
      isClosed := fun x hx hb => σ.isClosed x hx (h.boxFamily_eq ▸ hb)
      proper := fun K hK => σ.proper K (h.boxFamily_eq ▸ hK)
      cut_submersive := fun i j x hx ha hb =>
        let ⟨j', ha', hb'⟩ := h.exists_mem i j x.2 (σ.subset_box x hx) ha hb
        σ.cut_submersive i j' x hx ha' hb' }, rfl, rfl⟩

/-- Bordisms with coloured boundary may be cut along finer intervals. -/
theorem IsFinerCut.exists_stableBdryTuple {p : StableBdryTuple F E n d m k l}
    {J : ∀ i, IntSimplex (k' i) l} (h : IsFinerCut J p.1.1) :
    ∃ p' : StableBdryTuple F E n d m k' l, p'.1 = (J, p.1.2) := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  refine ⟨⟨(J, p.1.2), ⟨(J, q.1.2), ⟨r, fun β => ?_⟩, hdisj⟩, rfl,
    fun β => ⟨(htr β).1, ?_⟩, hG⟩, rfl⟩
  · obtain ⟨σ, hσI, hσG⟩ := hσ β
    obtain ⟨τ, hτI, hτG⟩ := IsFinerCut.exists_strSimplex (σ := σ) (J := J) (hσI.trans hI ▸ h)
    exact ⟨τ, hτI, hτG.trans hσG⟩
  · intro i j z hz h0 ha hb
    obtain ⟨σ, hσI, hσG⟩ := hσ β
    have hz' : z.1.1 ∈ Total.toInf '' σ.M := by
      rw [← σ.image_graphInf, hσG]
      exact ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := hz'
    have hbox := σ.subset_box x hx
    rw [hσI, hI, show x.2 = z.1.1.2 from congrArg Prod.snd hxz] at hbox
    obtain ⟨j', ha', hb'⟩ := h.exists_mem i j z.1.1.2 hbox ha hb
    exact (htr β).2 i j' z hz h0 ha' hb'

/-- When some interval of a bordism with coloured boundary is the whole segment, cutting the bordism
along other intervals in this direction does not leave its component. -/
theorem exists_edge_of_whole {p : StableBdryTuple F E n d m k 0} {J : ∀ i, IntSimplex (k i) 0}
    (ha : ∀ i, (J i).a 0 = (p.1.1 i).a 0)
    (hb : ∀ i, (J i).b (Fin.last _) = (p.1.1 i).b (Fin.last _))
    (h : ∀ i, J i = p.1.1 i ∨
      ∃ j, (p.1.1 i).a j = (p.1.1 i).a 0 ∧ (p.1.1 i).b j = (p.1.1 i).b (Fin.last _)) :
    ∃ e : StableBdryTuple F E n d m k 1,
      (e.spatial fun _ => 0).1 = (J, p.1.2) ∧ (e.spatial fun _ => 1) = p := by
  let f : Fin 2 → Fin 1 := fun _ => 0
  let J' := fun i => IntSimplex.conv ![0, 1] ((J i).spatial f) ((p.1.1 i).spatial f)
  have hJ : IsFinerCut J' (p.spatial f).1.1 := by
    have ha' : ∀ i s, (J' i).a 0 s = (p.1.1 i).a 0 (ExtSimplex.map f s) := fun i s => by
      change (1 - _) * (J i).a 0 _ + _ * (p.1.1 i).a 0 _ = _
      rw [ha]
      ring
    have hb' : ∀ i s, (J' i).b (Fin.last _) s = (p.1.1 i).b (Fin.last _) (ExtSimplex.map f s) :=
      fun i s => by
        change (1 - _) * (J i).b _ _ + _ * (p.1.1 i).b _ _ = _
        rw [hb]
        ring
    refine ⟨Set.ext fun y => forall_congr' fun i => ?_, fun i j y hy hj hj' => ?_⟩
    · rw [ha', hb']
      rfl
    · rcases h i with h | ⟨j', h₁, h₂⟩
      · have e : J' i = (p.1.1 i).spatial f := by
          change IntSimplex.conv _ _ _ = _
          rw [h, IntSimplex.conv_self]
        rw [e] at hj hj'
        exact ⟨j, hj, hj'⟩
      · exact ⟨j', (congrFun h₁ _).trans_le (hy i).1.le, (hy i).2.le.trans_eq (congrFun h₂ _).symm⟩
  obtain ⟨e, he⟩ := hJ.exists_stableBdryTuple
  have hid : ∀ g : Fin 1 → Fin 2, f ∘ g = id := fun g => funext fun i => Subsingleton.elim _ _
  have hs : ∀ (g : Fin 1 → Fin 2) (I : ∀ i, IntSimplex (k i) 0) i,
      ((I i).spatial f).spatial g = I i := fun g I i => by
    rw [← IntSimplex.spatial_comp, hid, IntSimplex.spatial_id]
  have hG : ∀ g : Fin 1 → Fin 2, (e.spatial g).1.2 = p.1.2 := fun g => by
    have h₁ : (e.spatial g).1.2 = ((p.spatial f).spatial g).1.2 := by
      change (fun β => GraphInf.map g ⁻¹' e.1.2 β) = _
      rw [he]
      rfl
    rw [h₁, ← StableBdryTuple.spatial_comp, hid, StableBdryTuple.spatial_id]
  have hI : ∀ (g : Fin 1 → Fin 2) i, (e.spatial g).1.1 i =
      IntSimplex.conv (![0, 1] ∘ g) (J i) (p.1.1 i) := fun g i => by
    have h₁ : (e.spatial g).1.1 i = (J' i).spatial g := by
      change (e.1.1 i).spatial g = _
      rw [he]
    rw [h₁, IntSimplex.conv_spatial, hs, hs]
  refine ⟨e, Prod.ext (funext fun i => (hI _ i).trans ?_) (hG _),
    Subtype.ext (Prod.ext (funext fun i => (hI _ i).trans ?_) (hG _))⟩
  · exact IntSimplex.conv_eq_left (fun _ => rfl) _ _
  · exact IntSimplex.conv_eq_right (fun _ => rfl) _ _

end Supplements
