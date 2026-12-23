/-
A nonseparating system of loops in the free model has independent homology classes.
-/
import Canon.Lemmas.StableMappingClass.Chord.Genus
import Canon.Lemmas.StableMappingClass.Chord.Homology
import Canon.Lemmas.StableMappingClass.Chord.OneFace
import Canon.Lemmas.StableMappingClass.FreeModel.Intersection
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent

/-!
# Nonseparating systems of loops

If the translates of finitely many disjoint essential loops cut the free model into regions
forming one orbit, then the homology classes of the loops are linearly independent: they lie in a
polygonal system with one face, whose arcs generate.

## Main results

* `loopChords`, `isSystem_loopChords`: the lifts of a loop system as a system of chords.
* `linearIndependent_homClass_of_singleOrbit`: independence.
-/

namespace StableMappingClass.FreeModel

open Surface Surface.Johnson Chord

noncomputable section

variable {g : ℕ} {ι : Type*}

attribute [local instance] ribbonLinearOrder

/-- The chords of all lifts of a family of loops. -/
def loopChords (x : ι → (FreeGroup (Fin g ⊕ Fin g))) : Set (Sym2 (FreeGroup (Fin g ⊕ Fin g))) :=
  {c | ∃ h i, c = s(h, h * x i)}

/-- The lifts of a loop system form a system. -/
theorem isSystem_loopChords [Finite ι] {x : ι → (FreeGroup (Fin g ⊕ Fin g))} (hx : IsLoopSystem x) :
    IsSystem (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ (loopChords x) where
  mem _ _ _ := trivial
  ne p q := by
    rintro ⟨h, i, e⟩ rfl
    rcases Sym2.eq_iff.mp e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [hx.ne_one i (mul_eq_left.mp (e₂.symm.trans e₁)),
      hx.ne_one i (mul_eq_left.mp (e₁.symm.trans e₂))]
  not_crosses := by
    rintro _ ⟨h, i, rfl⟩ _ ⟨k, j, rfl⟩ hc
    rw [crosses_mk] at hc
    refine hx.not_linked i j (h⁻¹ * k) ?_
    rw [← linked_mul_left h]
    simpa [mul_assoc] using hc
  translate_mem := by
    rintro w - _ ⟨h, i, rfl⟩
    exact ⟨w * h, i, by simp [mul_assoc]⟩
  finite_orbits := by
    classical
    have := Fintype.ofFinite ι
    refine ⟨Finset.univ.image fun i => s(1, x i), ?_⟩
    rintro _ ⟨h, i, rfl⟩
    exact ⟨h, trivial, _, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp⟩

/-- The relator has no homology class. -/
@[simp] theorem homClass_surfaceRelator : homClass (surfaceRelator g) = 0 := by
  funext y
  simp [homClass, expo_surfaceRelator]

/-- A loop other than the boundary and its inverse has points on both sides. -/
theorem isEssential_loop (hg : 0 < g) {w : FreeGroup (Fin g ⊕ Fin g)} (hw : w ≠ 1)
    (h₁ : w ≠ surfaceRelator g)
    (h₂ : w⁻¹ ≠ surfaceRelator g) : IsEssential Set.univ s((1 : FreeGroup (Fin g ⊕ Fin g)), w) := by
  intro p q e
  by_contra hcon
  push Not at hcon
  have hne : p ≠ q := by
    rintro rfl
    exact hw ((Sym2.eq_iff.mp e).elim (fun k => k.2.trans k.1.symm) fun k => k.2.trans k.1.symm)
  have hn := (isNext_iff hg).mp ⟨trivial, trivial, hne, hcon⟩
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h₁ (by simpa using hn)
  · exact h₂ (by rw [← mul_left_cancel_iff (a := w), mul_inv_cancel]; exact hn)

/-- A polygonal system of the free model has at most `2 g - 1` more arcs than faces. -/
theorem arcCount_le_faceCount_add (hg : 0 < g) {E : Set (Sym2 (FreeGroup (Fin g ⊕ Fin g)))}
    (hE : IsPolygonal (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E) :
    arcCount (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E + 1 ≤ faceCount (⊤ : Subgroup
        (FreeGroup (Fin g ⊕ Fin g))) Set.univ E + 2 * g := by
  have hrose := isPolygonal_roseSystem (g := g) hg
  have hQ := isSurface_freeGroup (g := g) hg
  have heq := hE.eulerChar_eq hQ hrose
  have hne : ∀ y : Fin g ⊕ Fin g, IsEssential Set.univ s((1 : FreeGroup (Fin g ⊕ Fin g)),
      FreeGroup.of y) := fun y => by
    refine isEssential_loop hg (FreeGroup.of_ne_one y) (fun e => ?_) fun e => ?_ <;>
      simpa [homClass_of, homClass_inv, homClass_surfaceRelator] using
        congrFun (congrArg homClass e) y
  have harc : arcCount (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ (roseSystem g) ≤ 2 * g :=
      by
    refine (Nat.card_le_card_of_surjective (fun y : Fin g ⊕ Fin g =>
      (Quot.mk _ ⟨s(1, FreeGroup.of y), Or.inr ⟨1, y, by simp⟩, hne y⟩ :
        ArcOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ (roseSystem g))) ?_).trans
            (by simp [two_mul])
    intro o
    induction o using Quot.ind with
    | mk c =>
      obtain ⟨c, hc, hce⟩ := c
      rcases hc with ⟨u, rfl⟩ | ⟨u, y, rfl⟩
      · obtain ⟨z, -, hz⟩ := hce u (u * surfaceRelator g) rfl
        exact absurd hz (((isNext_iff hg).2 rfl).2.2.2 z trivial)
      · exact ⟨y, Quot.sound ⟨u, trivial, by simp⟩⟩
  have hface : 1 ≤ faceCount (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ (roseSystem g) :=
      by
    have := finite_cornerOrbit hQ.toIsActing hrose.toIsSystem
    have y : Fin g ⊕ Fin g := Sum.inl ⟨0, hg⟩
    have hc : IsCorner Set.univ (roseSystem g) ((1 : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of y) :=
        by
      refine ⟨Or.inr ⟨1, y, by simp⟩, fun h => ?_⟩
      obtain ⟨z, hz, hb⟩ := hne y _ _ rfl
      exact h.2.2.2 z hz hb
    have : Nonempty (Quot (FaceStep (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ
        (roseSystem g))) :=
      ⟨Quot.mk _ (Quot.mk _ ⟨_, hc⟩)⟩
    exact Nat.card_pos
  simp only [eulerChar] at heq
  omega

/-- Disjoint essential loops whose complement is connected have linearly independent classes. -/
theorem linearIndependent_homClass_of_singleOrbit [Finite ι] (hg : 0 < g)
    {x : ι → (FreeGroup (Fin g ⊕ Fin g))}
    (hx : IsLoopSystem x) (h₁ : ∀ i, x i ≠ surfaceRelator g)
    (h₂ : ∀ i, (x i)⁻¹ ≠ surfaceRelator g)
    (horb : ∀ R R', IsRegion Set.univ (loopChords x) R → IsRegion Set.univ (loopChords x) R' →
      ∃ h ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))), (h • ·) '' R = R') :
    LinearIndependent ℚ fun i => homClass (x i) := by
  obtain ⟨E, hE, hxE, -⟩ := (isSystem_loopChords hx).exists_polygonal (isSurface_freeGroup hg)
    (isPolygonal_roseSystem hg)
  have hchi := arcCount_le_faceCount_add hg hE
  obtain ⟨E', hE', hxE', hface, hcount⟩ :=
    exists_faceCount_le_one (isSurface_freeGroup hg) (isSystem_loopChords hx) hE hxE horb
  have hrank : Module.finrank ℚ (Fin g ⊕ Fin g → ℚ) = 2 * g := by simp [two_mul]
  refine linearIndependent_chordClasses homClass isActing_freeGroup hE' (Set.mem_univ (1 : FreeGroup
      (Fin g ⊕ Fin g)))
    (fun y _ => ⟨y, trivial, mul_one y⟩) (fun _ _ _ _ => homClass_mul _ _) ?_ ?_ (by omega) x
    (fun _ => trivial) (fun i => hxE' ⟨1, i, by simp⟩) (fun i => ?_) fun i j h _ e => ?_
  · rw [← (Pi.basisFun ℚ (Fin g ⊕ Fin g)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨FreeGroup.of y, trivial, by simp [Pi.basisFun_apply]⟩
  · intro z _ hz
    have hzeq := (isNext_iff hg).mp hz
    rw [smul_eq_mul, mul_one, one_mul] at hzeq
    rw [hzeq, homClass_surfaceRelator]
  · simpa using isEssential_loop hg (hx.ne_one i) (h₁ i) (h₂ i)
  · simp only [smul_eq_mul, mul_one, translate_mk] at e
    rcases Sym2.eq_iff.mp e with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact congrArg Prod.fst (hx.germ_injective (a₁ := (i, true)) (a₂ := (j, true))
        (by simpa using e))
    · exact congrArg Prod.fst (hx.germ_injective (a₁ := (i, true)) (a₂ := (j, false))
        (by simpa using eq_inv_of_mul_eq_one_right e))

end

end StableMappingClass.FreeModel
