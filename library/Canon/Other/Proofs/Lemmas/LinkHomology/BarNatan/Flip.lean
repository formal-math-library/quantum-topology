import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Tubes
import Canon.Other.Proofs.LinkHomology.BarNatan.SideBySide

/-!
# Cobordisms turned upside down

Turning upside down exchanges source and target, reverses stacking and respects products, further
circles and tubes.
-/

namespace Canon.BarNatan

open ComponentData Sum

variable {n : ℕ} {S T U : Smoothing n}

/-- Exchange the source and the target among the boundary labels. -/
def flipAtom : Atom S T → Atom T S :=
  Sum.elim (inr ∘ inl) (Sum.map id inr)

@[simp] theorem flipAtom_flipAtom (a : Atom S T) : flipAtom (flipAtom a) = a := by
  rcases a with a | a | a <;> rfl

theorem flipAtom_injective : Function.Injective (flipAtom : Atom S T → Atom T S) :=
  Function.LeftInverse.injective flipAtom_flipAtom

namespace ComponentData

theorem boundaryCircles_map_flipAtom (p : ComponentData (Atom S T)) :
    boundaryCircles (p.map flipAtom) = boundaryCircles p := by
  have h₁ : (p.map flipAtom).boundary.toLeft = p.boundary.toRight.toLeft := by
    ext; simp [flipAtom]
  have h₂ : (p.map flipAtom).boundary.toRight.toLeft = p.boundary.toLeft := by
    ext; simp [flipAtom]
  have h₃ : walls (p.map flipAtom) = walls p := by
    ext; simp [walls, flipAtom]
  have h₄ : closureUnder T.arc S.arc = closureUnder S.arc T.arc := by
    funext i
    ext j
    rw [mem_closureUnder_iff T.arc.injective S.arc.injective,
      mem_closureUnder_iff S.arc.injective T.arc.injective]
    constructor <;> exact fun h => Relation.EqvGen.mono (fun _ _ => Or.symm) _ _ h
  rw [boundaryCircles, boundaryCircles, h₁, h₂, h₃, h₄, add_comm p.boundary.toRight.toLeft.card]

theorem IsSurface.map_flipAtom {p : ComponentData (Atom S T)} (hp : p.IsSurface) :
    (p.map flipAtom).IsSurface := by
  have hw : walls (p.map flipAtom) = walls p := by ext; simp [walls, flipAtom]
  obtain ⟨h, g, hg⟩ := hp
  refine ⟨hw ▸ fun i hi => (h i hi).symm, g, ?_⟩
  rw [boundaryCircles_map_flipAtom, hw, map_degree]
  exact hg

end ComponentData

namespace Cobordism

/-- The cobordism turned upside down. -/
def flip (f : Cobordism S T) : Cobordism T S where
  components := f.components.map (ComponentData.map flipAtom)
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    obtain ⟨a, rfl⟩ : ∃ b, flipAtom b = a := ⟨flipAtom a, flipAtom_flipAtom a⟩
    simpa only [map_boundary, Finset.mem_image, flipAtom_injective.eq_iff, exists_eq_right]
      using f.countP_eq_one a
  isSurface p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (f.isSurface q hq).map_flipAtom

@[simp] theorem flip_components (f : Cobordism S T) :
    f.flip.components = f.components.map (ComponentData.map flipAtom) :=
  rfl

@[simp] theorem flip_flip (f : Cobordism S T) : f.flip.flip = f := by
  refine Cobordism.ext ?_
  rw [flip_components, flip_components, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' f.components]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext
    (by simp [Finset.image_image, Function.comp_def]) rfl rfl

@[simp] theorem flip_id (S : Smoothing n) : (Cobordism.id S).flip = Cobordism.id S := by
  refine Cobordism.ext ?_
  rw [flip_components, id_components]
  simp only [idComponents, Multiset.map_add, Multiset.map_map]
  congr 1 <;> refine Multiset.map_congr rfl fun x _ => ComponentData.ext ?_ rfl rfl <;>
    simp [cylinder, curtain, flipAtom, Finset.pair_comm]

theorem flip_comp (f : Cobordism S T) (g : Cobordism T U) :
    (f.comp g).flip = g.flip.comp f.flip := by
  refine Cobordism.ext ?_
  let σ : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) →
      U.Circle ⊕ (T.Circle ⊕ (S.Circle ⊕ Fin n)) :=
    Sum.elim (inr ∘ inr ∘ inl) (Sum.elim (inr ∘ inl) (Sum.map id (inr ∘ inr)))
  have hσ : Function.Injective σ := by
    rintro (a | a | a | a) (c | c | c | c) h <;> simp [σ] at h ⊢ <;> exact h
  simp only [flip_components, comp_components, compComponents, Multiset.map_map]
  rw [add_comm (Multiset.map _ g.components)]
  have e : f.components.map (ComponentData.map upperIncl ∘ ComponentData.map flipAtom) +
      g.components.map (ComponentData.map lowerIncl ∘ ComponentData.map flipAtom) =
      (f.components.map (ComponentData.map lowerIncl) +
        g.components.map (ComponentData.map upperIncl)).map (ComponentData.map σ) := by
    simp only [Multiset.map_add, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun p _ => ?_ <;>
      simp only [Function.comp_apply, ComponentData.map_map] <;>
      congr 1 <;> funext x <;> rcases x with x | x | x <;> rfl
  rw [e, amalgamate_map hσ, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply]
  refine map_comap_of_pullback _ (fun x => ?_) (fun c b h => ?_) p
  · rcases x with x | x | x <;> rfl
  · rcases c with c | c | c | c <;> rcases b with b | b | b <;>
      simp [σ, outerIncl] at h <;> subst h
    exacts [⟨inl c, rfl, rfl⟩, ⟨inr (inl c), rfl, rfl⟩, ⟨inr (inr c), rfl, rfl⟩]

theorem flip_addTube (f : Cobordism S T) (a b : Atom S T) :
    (f.addTube a b).flip = f.flip.addTube (flipAtom a) (flipAtom b) := by
  refine Cobordism.ext ?_
  show (insertComponent (bridge a b) f.components).map (ComponentData.map flipAtom) =
    insertComponent (bridge (flipAtom a) (flipAtom b))
      (f.components.map (ComponentData.map flipAtom))
  rw [← f.isSeparated.amalgamate_cons, ← amalgamate_map flipAtom_injective, Multiset.map_cons,
    map_bridge]
  exact f.flip.isSeparated.amalgamate_cons _

theorem flip_addCircles (g : Cobordism S T) (C : Type) [Fintype C] [DecidableEq C] :
    (g.addCircles C).flip = g.flip.addCircles C := by
  refine Cobordism.ext ?_
  simp only [flip_components, addCircles, Multiset.map_add, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x <;> rfl
  · conv_rhs => rw [← id_components, ← flip_id, flip_components, id_components, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x <;> rfl

theorem flip_dots {f : Cobordism S T} (hf : ∀ p ∈ f.components, p.dots = 0) :
    ∀ p ∈ f.flip.components, p.dots = 0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact hf q hq

end Cobordism

end Canon.BarNatan
