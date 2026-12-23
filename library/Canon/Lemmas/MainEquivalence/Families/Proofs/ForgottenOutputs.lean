import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.NodeBijective

/-!
# Parts with all inputs of the whole

A map to a part with the inputs of the whole, after which no colour acts and the labels of the
modules correspond, keeps the nodes.

## Main result

* `SatakeTheory.MainEquivalence.isNodeBijective_of_pre_eq`.
-/

universe w

open CategoryTheory LanglandsTheory LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.ModuleOperation

namespace SatakeTheory.MainEquivalence

/-- When nothing acts after a part that begins with the inputs of the whole, the nodes correspond if
the labels do. -/
theorem isNodeBijective_of_pre_eq {a b c : HeckeActionOperad.{w}} {f : a ⟶ b} {g : a ⟶ c}
    (o : (⟨a, c, g⟩ : ModuleOperation.{w}) ⟶ ⟨a, b, f⟩) (hpre : o.pre = 𝟙 a)
    (hact : ∀ x, o.post.act x = none) (hl : Function.Bijective o.post.label) :
    IsNodeBijective o := by
  have eg : g = f.comp o.post :=
    (fac_hom o).trans ((congrArg (fun e : a ⟶ a => e.comp (f.comp o.post)) hpre).trans
      (Hom.id_comp _))
  -- the same colours act
  have hs : ∀ x, (g.act x).isSome ↔ (f.act x).isSome := fun x => by
    rw [eg]
    refine (isSome_compAct f o.post x).trans (or_iff_left ?_)
    rintro ⟨y, -, hy⟩
    simp [hact y] at hy
  have hi : actingInputs (⟨a, c, g⟩ : ModuleOperation.{w}) =
      actingInputs (⟨a, b, f⟩ : ModuleOperation.{w}) :=
    Set.ext fun x => and_congr_left' (hs x)
  have hU : ∀ n : GlobalNode (⟨a, b, f⟩ : ModuleOperation.{w}), (n.lift o).inputs = n.inputs :=
    fun n => Set.ext fun x => by
      change _ ∧ ((o.pre.act x).isSome ∨ ∃ y, o.pre.points.index x = some y ∧ y ∈ n.inputs) ↔ _
      rw [hpre]
      refine ⟨?_, fun h => ⟨hi ▸ n.inputs_subset h, Or.inr ⟨x, rfl, h⟩⟩⟩
      rintro ⟨-, h | ⟨y, hy, h⟩⟩
      · exact nomatch h
      · exact Option.some_injective _ hy ▸ h
  refine ⟨⟨fun n m e => GlobalNode.ext ?_ (hl.1.image_injective (congrArg GlobalNode.punctured e)),
    fun n => ?_⟩, fun {n m} h => ⟨(Set.image_subset_image_iff hl.1).1 h.1, fun x hx j hj => ?_⟩, hl⟩
  · rw [← hU n, ← hU m, e]
  · refine ⟨⟨n.inputs, labelMap o ⁻¹' n.punctured, hi ▸ n.inputs_subset, fun x y h hy =>
      n.mem_of_before x y ?_ hy⟩, GlobalNode.ext (hU _) (Set.image_preimage_eq _ hl.2)⟩
    have hx := f.acting_of_before x y h
    change g.before x y
    rw [eg]
    exact ⟨⟨(isSome_compAct f o.post x).2 (Or.inl hx.1.1), hx.1.2⟩,
      ⟨(isSome_compAct f o.post y).2 (Or.inl hx.2.1), hx.2.2⟩, Or.inl ⟨hx.1.1, hx.2.1, h⟩⟩
  · rw [← hU n, ← hU m] at hx
    obtain ⟨l, hl', i, rfl⟩ := hj
    have hr : Reaches (⟨a, c, g⟩ : ModuleOperation.{w}) x (o.post.label (l i)) := by
      have hfx : f.act x = some l := hl'
      refine ⟨fun i => o.post.label (l i), ((congrArg (fun e : a ⟶ c => e.act x) eg).trans
        (compAct_of_none f o.post (f.index_of_act x (by simp [hfx])))).trans ?_, i, rfl⟩
      rw [hfx]
      rfl
    exact (hl.1.mem_set_image).1 (h.2 x hx _ hr)

end SatakeTheory.MainEquivalence
