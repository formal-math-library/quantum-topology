/-
The genus of the free model and the systems in it that cut nothing.
-/
import Canon.Lemmas.StableMappingClass.Chord.GapRegions
import Canon.Lemmas.StableMappingClass.Chord.GenusModel
import Canon.Lemmas.StableMappingClass.FreeModel.LoopArcs
import Canon.Lemmas.StableMappingClass.FreeModel.Nonseparating

/-!
# Inputs of the arc model of the free model

The free model has one boundary circle and genus at least `g`.  A system of arcs is the system of
the lifts of the loops of its ends, so it cuts nothing only if their classes are independent.

## Main results

* `StableMappingClass.FreeModel.le_genus_univ`: the genus.
* `StableMappingClass.FreeModel.linearIndepOn_of_stays`: cutting nothing gives independence.
-/

namespace StableMappingClass.FreeModel

open Chord Connectivity Surface Surface.Johnson
open scoped Classical

noncomputable section

variable {g : ℕ}

attribute [local instance] ribbonLinearOrder

/-- The group of the whole surface is the whole group. -/
theorem regionGroup_univ : regionGroup (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) (Set.univ : Set
    (FreeGroup (Fin g ⊕ Fin g))) = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨trivial, fun _ => iff_of_true trivial trivial⟩

/-- The free model has at most one boundary circle. -/
theorem boundaryCount_le_one (hg : 0 < g) :
    boundaryCount (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) (Set.univ : Set
        (FreeGroup (Fin g ⊕ Fin g))) ≤ 1 := by
  have key : ∀ c : {c : (FreeGroup (Fin g ⊕ Fin g)) × (FreeGroup (Fin g ⊕ Fin g)) // IsCorner
      Set.univ (boundaryChords (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g)))) c},
      c.1.1 = c.1.2 * surfaceRelator g := by
    rintro ⟨⟨x, y⟩, ⟨u, v, e, huv⟩, hn⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd huv hn
    · exact (isNext_iff hg).1 huv
  have : Subsingleton (CornerOrbit (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ
      (boundaryChords (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))))) := by
    refine ⟨fun p q => Quot.induction_on₂ p q fun c d => Quot.sound
      ⟨d.1.2 * (c.1.2)⁻¹, trivial, Prod.ext ?_ ?_⟩⟩
    · simp [key c, key d, mul_assoc]
    · simp
  rw [boundaryCount, faceCount]
  exact Finite.card_le_one_iff_subsingleton.2
    ⟨fun p q => Quot.induction_on₂ p q fun _ _ => congrArg _ (Subsingleton.elim _ _)⟩

/-- The free model has genus at least `g`. -/
theorem le_genus_univ (hg : 0 < g) :
    g ≤ genus (regionGroup (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) (Set.univ : Set
        (FreeGroup (Fin g ⊕ Fin g)))) (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))) := by
  rw [regionGroup_univ]
  have hQ := isSurface_freeGroup (g := g) hg
  have hE := isPolygonal_roseSystem (g := g) hg
  obtain ⟨E, hE', -, hface, -⟩ := exists_faceCount_le_one hQ
    (hE.isSystem_boundaryChords hQ.toIsActing) hE hE.boundaryChords_subset
    fun R R' hR hR' => ⟨1, trivial, by
      simp [eq_of_isRegion_boundaryChords hR, eq_of_isRegion_boundaryChords hR']⟩
  have harcs : Module.finrank ℚ (Fin g ⊕ Fin g → ℚ) ≤ arcCount (⊤ : Subgroup
      (FreeGroup (Fin g ⊕ Fin g))) Set.univ E := by
    refine finrank_le_arcCount homClass isActing_freeGroup hE' (Set.mem_univ (1 : FreeGroup
        (Fin g ⊕ Fin g)))
      (fun y _ => ⟨y, trivial, mul_one y⟩) (fun _ _ _ _ => homClass_mul _ _) ?_ fun z _ hz => ?_
    · rw [← (Pi.basisFun ℚ (Fin g ⊕ Fin g)).span_eq]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨FreeGroup.of y, trivial, by simp [Pi.basisFun_apply]⟩
    · have hzeq := (isNext_iff hg).mp hz
      rw [smul_eq_mul, mul_one, one_mul] at hzeq
      rw [hzeq, homClass_surfaceRelator]
  have hrank : Module.finrank ℚ (Fin g ⊕ Fin g → ℚ) = 2 * g := by simp [two_mul]
  have h2 := hE'.two_mul_genus hQ
  have hr := boundaryCount_le_one (g := g) hg
  simp only [eulerChar] at h2
  omega

variable {hg : 0 < g} {D : Finset (loopData hg).Dart}

/-- The ends of a system of arcs, one for each arc, form a system of loops. -/
theorem isLoopSystem_loopOf (hinj : Set.InjOn (loopData hg).arc D)
    (hsys : (loopData hg).IsSystem (D.image (loopData hg).arc)) :
    IsLoopSystem fun d : D => loopOf d.1 where
  ne_one d h := d.1.ne (inv_mul_eq_one.1 h)
  germ_injective := by
    have key : ∀ p : D × Bool, germ (fun d : D => loopOf d.1) p =
        loopOf (bif p.2 then p.1.1 else (loopData hg).rev p.1.1) := by
      rintro ⟨d, _ | _⟩ <;> simp [germ, loopOf_rev]
    rintro ⟨d, b⟩ ⟨e, c⟩ h
    rw [key, key] at h
    have h' := loopOf_injective h
    have hde : d = e := by
      refine Subtype.ext (hinj d.2 e.2 ?_)
      cases b <;> cases c <;> simp only [cond_true, cond_false] at h'
      · simpa [(loopData hg).arc_rev] using congrArg (loopData hg).arc h'
      · simpa [(loopData hg).arc_rev] using congrArg (loopData hg).arc h'
      · simpa [(loopData hg).arc_rev] using congrArg (loopData hg).arc h'
      · exact congrArg (loopData hg).arc h'
    subst hde
    cases b <;> cases c <;> simp only [cond_true, cond_false] at h'
    · rfl
    · exact absurd h' ((loopData hg).rev_ne _)
    · exact absurd h'.symm ((loopData hg).rev_ne _)
    · rfl
  not_linked d e h := by
    have hc : (loopData hg).Compat ((loopData hg).arc e.1) ((loopData hg).arc d.1) := fun _ hc _ hf
        =>
      (isSystem_chordsOf _ hsys).not_crosses _ ⟨_, Finset.mem_image_of_mem _ e.2, hc⟩ _
        ⟨_, Finset.mem_image_of_mem _ d.2, hf⟩
    exact fun hl => compat_iff.1 hc h (linked_comm.1 hl)

/-- A system of arcs consists of the lifts of the loops of its ends. -/
theorem chordsOf_eq_loopChords :
    chordsOf (D.image (loopData hg).arc) = loopChords fun d : D => loopOf d.1 := by
  ext c
  constructor
  · rintro ⟨a, ha, hc⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k, -, rfl⟩ : c ∈ dartOrbit d := hc
    exact ⟨k * base d.1.1, ⟨d, hd⟩, by simp [dartChord, loopOf, mul_assoc]⟩
  · rintro ⟨h, d, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ d.2, h * (base d.1.1.1)⁻¹, trivial,
      by simp [dartChord, loopOf, mul_assoc]⟩

/-- The loop of an end is neither the relator nor its inverse. -/
theorem loopOf_ne_relator (d : (loopData hg).Dart) :
    loopOf d ≠ surfaceRelator g ∧ (loopOf d)⁻¹ ≠ surfaceRelator g := by
  constructor <;> intro h <;>
    [obtain ⟨z, hz, hb⟩ := (isArcChord_loopOf d).1 1 (loopOf d) rfl;
     obtain ⟨z, hz, hb⟩ := (isArcChord_loopOf d).1 (loopOf d) 1 Sym2.eq_swap]
  · exact ((isNext_iff hg).2 (by rw [h, one_mul])).2.2.2 z hz hb
  · exact ((isNext_iff hg).2 (by rw [← h, mul_inv_cancel])).2.2.2 z hz hb

/-- A system of arcs that cuts nothing has independent classes. -/
theorem linearIndepOn_of_stays {gen : Set (FreeGroup (Fin g ⊕ Fin g)) → ℕ}
    {hgen : IsRegionGenus (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ gen}
    {hbound : ∃ B, ∀ ρ, (loopData hg).IsSystem ρ → ρ.card ≤ B}
    (hinj : Set.InjOn (loopData hg).arc D)
    (hsys : (loopData hg).IsSystem (D.image (loopData hg).arc))
    (h : (arcModel (isSurface_freeGroup hg) hgen hbound).Stays ∅
      (D.image (loopData hg).arc)) :
    LinearIndepOn ℚ (homClass ∘ loopOf) (D : Set (loopData hg).Dart) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · simp
  have horb := (stays_empty_iff_singleOrbit hgen hbound hsys d₀).1 h
  rw [chordsOf_eq_loopChords] at horb
  exact linearIndependent_homClass_of_singleOrbit hg (isLoopSystem_loopOf hinj hsys)
    (fun d => (loopOf_ne_relator d.1).1) (fun d => (loopOf_ne_relator d.1).2) horb

end

end StableMappingClass.FreeModel
