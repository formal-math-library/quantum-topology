/-
The classes of the chords of a one-vertex system in a vector space of the abelianisation.
-/
import Canon.Lemmas.StableMappingClass.Chord.Corners
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Homology classes of chords

If the marked points form one orbit, the elements carrying the base point along chords of a
polygonal system generate the group.  An additive map to a rational vector space that kills the
boundary element and has spanning image is spanned by its values on one chord of each arc; so when
the arcs are no more than the dimension, the values on any of them are linearly independent.
-/

open Module

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E : Set (Sym2 P)} {x₀ : P}

/-- With one orbit of points, the chords at the base point generate the group. -/
theorem mem_closure_chordElements (hA : IsActing H Q) (hE : IsPolygonal H Q E) (hx₀ : x₀ ∈ Q)
    (horb : ∀ x ∈ Q, ∃ g ∈ H, g • x₀ = x) {h : π} (hh : h ∈ H) :
    h ∈ Subgroup.closure {g | g ∈ H ∧ s(x₀, g • x₀) ∈ E} := by
  suffices key : ∀ y, Relation.ReflTransGen (fun u v => s(u, v) ∈ E) x₀ y →
      ∃ g ∈ Subgroup.closure {g | g ∈ H ∧ s(x₀, g • x₀) ∈ E}, g ∈ H ∧ g • x₀ = y by
    obtain ⟨g, hg, hgH, heq⟩ :=
      key _ (hE.reflTransGen_chord hA hx₀ (hA.smul_mem h hh x₀ hx₀))
    exact hA.eq_of_smul_eq hgH hh hx₀ heq ▸ hg
  intro y hy
  induction hy with
  | refl => exact ⟨1, one_mem _, H.one_mem, one_smul π x₀⟩
  | @tail u v _ huv ih =>
    obtain ⟨g, hg, hgH, rfl⟩ := ih
    obtain ⟨k, hk, rfl⟩ := horb v (hE.mem_right huv)
    refine ⟨g * (g⁻¹ * k), mul_mem hg (Subgroup.subset_closure ⟨?_, ?_⟩), ?_, ?_⟩
    · exact H.mul_mem (H.inv_mem hgH) hk
    · simpa [mul_smul] using hE.translate_mem g⁻¹ (H.inv_mem hgH) _ huv
    · exact H.mul_mem hgH (H.mul_mem (H.inv_mem hgH) hk)
    · simp

/-- An inessential chord at the base point is the boundary element or its inverse. -/
theorem isNext_or_isNext_inv (hA : IsActing H Q) (hx₀ : x₀ ∈ Q) {h : π} (hh : h ∈ H)
    (hne : x₀ ≠ h • x₀) (hess : ¬IsEssential Q s(x₀, h • x₀)) :
    IsNext Q x₀ (h • x₀) ∨ IsNext Q x₀ (h⁻¹ • x₀) := by
  obtain ⟨u, v, huv, hnone⟩ : ∃ u v, s(x₀, h • x₀) = s(u, v) ∧ ∀ z ∈ Q, ¬Between u z v := by
    unfold IsEssential at hess
    push Not at hess
    exact hess
  have hy := hA.smul_mem h hh x₀ hx₀
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hx₀, hy, hne, hnone⟩
  · refine Or.inr ⟨hx₀, hA.smul_mem _ (H.inv_mem hh) x₀ hx₀, fun e => hne ?_, fun z hz hb => ?_⟩
    · conv_rhs => rw [e, smul_inv_smul]
    · refine hnone (h • z) (hA.smul_mem h hh z hz) ?_
      simpa using hA.between_smul h hh x₀ hx₀ z hz _ (hA.smul_mem _ (H.inv_mem hh) x₀ hx₀) hb

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (f : π → V)

/-- A spanning additive map that kills the boundary is spanned by its values on one element for
each arc, and agrees with them up to sign along the chords. -/
theorem exists_arcClasses (hA : IsActing H Q) (hE : IsPolygonal H Q E) (hx₀ : x₀ ∈ Q)
    (horb : ∀ x ∈ Q, ∃ g ∈ H, g • x₀ = x) (hf : ∀ g ∈ H, ∀ k ∈ H, f (g * k) = f g + f k)
    (hspan : ⊤ ≤ Submodule.span ℚ (f '' H))
    (hbd : ∀ z ∈ H, IsNext Q x₀ (z • x₀) → f z = 0) :
    ∃ y : ArcOrbit H Q E → π, ⊤ ≤ Submodule.span ℚ (Set.range fun o => f (y o)) ∧
      ∀ h ∈ H, ∀ hh : s(x₀, h • x₀) ∈ E ∧ IsEssential Q s(x₀, h • x₀),
        f h = f (y (Quot.mk _ ⟨_, hh⟩)) ∨ f h = -f (y (Quot.mk _ ⟨_, hh⟩)) := by
  have h1 : f 1 = 0 := by simpa using hf 1 H.one_mem 1 H.one_mem
  have hinv : ∀ g ∈ H, f g⁻¹ = -f g := fun g hg => by
    have := hf g hg g⁻¹ (H.inv_mem hg)
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have hrep : ∀ o : ArcOrbit H Q E, ∃ y ∈ H, ∃ hy : s(x₀, y • x₀) ∈ E ∧
      IsEssential Q s(x₀, y • x₀), (Quot.mk _ ⟨_, hy⟩ : ArcOrbit H Q E) = o := by
    intro o
    induction o using Quot.ind with
    | mk c =>
      obtain ⟨c, hc, hce⟩ := c
      induction c using Sym2.ind with
      | h u v =>
        obtain ⟨g, hg, rfl⟩ := horb u (hE.mem u v hc)
        obtain ⟨k, hk, rfl⟩ := horb v (hE.mem_right hc)
        have he : translate g s(x₀, (g⁻¹ * k) • x₀) = s(g • x₀, k • x₀) := by simp [mul_smul]
        refine ⟨g⁻¹ * k, H.mul_mem (H.inv_mem hg) hk, ⟨?_, ?_⟩, Quot.sound ⟨g, hg, he⟩⟩
        · simpa [mul_smul] using hE.translate_mem g⁻¹ (H.inv_mem hg) _ hc
        · intro p q hpq
          obtain ⟨z, hz, hzb⟩ := hce (g • p) (g • q) (by rw [← he, hpq, translate_mk])
          have hp : p ∈ Q ∧ q ∈ Q := by
            have hm := hE.translate_mem g⁻¹ (H.inv_mem hg) _ hc
            rw [← he, translate_inv_translate, hpq] at hm
            exact ⟨hE.mem p q hm, hE.mem_right hm⟩
          refine ⟨g⁻¹ • z, hA.smul_mem _ (H.inv_mem hg) z hz, ?_⟩
          simpa using hA.between_smul _ (H.inv_mem hg) _ (hA.smul_mem g hg p hp.1) _ hz _
            (hA.smul_mem g hg q hp.2) hzb
  choose y hyH hyE hyo using hrep
  -- an element along an essential chord agrees with the representative of its arc up to inverse
  have hsame : ∀ h ∈ H, ∀ hh : s(x₀, h • x₀) ∈ E ∧ IsEssential Q s(x₀, h • x₀),
      f h = f (y (Quot.mk _ ⟨_, hh⟩)) ∨ f h = -f (y (Quot.mk _ ⟨_, hh⟩)) := by
    intro h hh he
    obtain ⟨g, hg, hgc⟩ := (arcOrbit_mk_eq_iff (H := H) (Q := Q) (E := E)).mp
      (hyo (Quot.mk _ ⟨_, he⟩))
    simp only [translate_mk, smul_smul] at hgc
    rcases Sym2.eq_iff.mp hgc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · have hg1 := hA.eq_one_of_smul_eq g hg x₀ hx₀ e₁
      rw [hg1, one_mul] at e₂
      exact Or.inl (congrArg f (hA.eq_of_smul_eq hh (hyH _) hx₀ e₂.symm))
    · have hgh := hA.eq_of_smul_eq hg hh hx₀ e₁
      have hgy := hA.eq_one_of_smul_eq _ (H.mul_mem hg (hyH _)) x₀ hx₀ e₂
      rw [hgh] at hgy
      refine Or.inr ?_
      have := hinv _ (hyH (Quot.mk _ ⟨_, he⟩))
      exact (congrArg f (inv_eq_of_mul_eq_one_left hgy).symm).trans this
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range fun o => f (y o)) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨h, hh, rfl⟩
    suffices key : h ∈ H ∧ f h ∈ Submodule.span ℚ (Set.range fun o => f (y o)) from key.2
    have hcl := mem_closure_chordElements hA hE hx₀ horb hh
    clear hh
    induction hcl using Subgroup.closure_induction with
    | one => exact ⟨H.one_mem, by simp [h1]⟩
    | mul a b _ _ ha hb =>
      exact ⟨H.mul_mem ha.1 hb.1, by rw [hf a ha.1 b hb.1]; exact add_mem ha.2 hb.2⟩
    | inv a _ ha => exact ⟨H.inv_mem ha.1, by rw [hinv a ha.1]; exact neg_mem ha.2⟩
    | mem a ha =>
      refine ⟨ha.1, ?_⟩
      by_cases he : IsEssential Q s(x₀, a • x₀)
      · rcases hsame a ha.1 ⟨ha.2, he⟩ with e | e <;> rw [e]
        exacts [Submodule.subset_span ⟨_, rfl⟩, neg_mem (Submodule.subset_span ⟨_, rfl⟩)]
      · rcases isNext_or_isNext_inv hA hx₀ ha.1 (hE.ne _ _ ha.2) he with e | e
        · rw [hbd a ha.1 e]; exact zero_mem _
        · have := hbd a⁻¹ (H.inv_mem ha.1) e
          rw [hinv a ha.1, neg_eq_zero] at this
          rw [this]; exact zero_mem _
  exact ⟨y, htop, hsame⟩

/-- A polygonal system has at least as many arcs as the dimension of a spanning additive map that
kills the boundary. -/
theorem finrank_le_arcCount [FiniteDimensional ℚ V] (hA : IsActing H Q) (hE : IsPolygonal H Q E)
    (hx₀ : x₀ ∈ Q) (horb : ∀ x ∈ Q, ∃ g ∈ H, g • x₀ = x)
    (hf : ∀ g ∈ H, ∀ k ∈ H, f (g * k) = f g + f k) (hspan : ⊤ ≤ Submodule.span ℚ (f '' H))
    (hbd : ∀ z ∈ H, IsNext Q x₀ (z • x₀) → f z = 0) :
    finrank ℚ V ≤ arcCount H Q E := by
  obtain ⟨y, htop, -⟩ := exists_arcClasses f hA hE hx₀ horb hf hspan hbd
  have : Finite (ArcOrbit H Q E) := finite_arcOrbit hA hE.toIsSystem
  have := Fintype.ofFinite (ArcOrbit H Q E)
  rw [arcCount, Nat.card_eq_fintype_card]
  calc finrank ℚ V = finrank ℚ (⊤ : Submodule ℚ V) := (_root_.finrank_top ℚ V).symm
    _ ≤ finrank ℚ (Submodule.span ℚ (Set.range fun o => f (y o))) := Submodule.finrank_mono htop
    _ ≤ Fintype.card (ArcOrbit H Q E) := finrank_range_le_card _

/-- The values of a spanning additive map that kills the boundary, on one chord for each of at most
`finrank` arcs, are linearly independent. -/
theorem linearIndependent_chordClasses [FiniteDimensional ℚ V] (hA : IsActing H Q)
    (hE : IsPolygonal H Q E) (hx₀ : x₀ ∈ Q) (horb : ∀ x ∈ Q, ∃ g ∈ H, g • x₀ = x)
    (hf : ∀ g ∈ H, ∀ k ∈ H, f (g * k) = f g + f k)
    (hspan : ⊤ ≤ Submodule.span ℚ (f '' H))
    (hbd : ∀ z ∈ H, IsNext Q x₀ (z • x₀) → f z = 0)
    (hcard : arcCount H Q E ≤ finrank ℚ V) {ι : Type*} (x : ι → π) (hx : ∀ i, x i ∈ H)
    (hmem : ∀ i, s(x₀, x i • x₀) ∈ E) (hess : ∀ i, IsEssential Q s(x₀, x i • x₀))
    (hinj : ∀ i j, ∀ g ∈ H, translate g s(x₀, x i • x₀) = s(x₀, x j • x₀) → i = j) :
    LinearIndependent ℚ fun i => f (x i) := by
  obtain ⟨y, htop, hsame⟩ := exists_arcClasses f hA hE hx₀ horb hf hspan hbd
  have hfin : Finite (ArcOrbit H Q E) := finite_arcOrbit hA hE.toIsSystem
  have := Fintype.ofFinite (ArcOrbit H Q E)
  have hcard' : Fintype.card (ArcOrbit H Q E) = finrank ℚ V := by
    rw [← Nat.card_eq_fintype_card]
    exact le_antisymm hcard (finrank_le_arcCount f hA hE hx₀ horb hf hspan hbd)
  have hy := linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard'
  let o : ι → ArcOrbit H Q E := fun i => Quot.mk _ ⟨_, hmem i, hess i⟩
  have ho : Function.Injective o := fun i j h => by
    obtain ⟨g, hg, hgc⟩ := arcOrbit_mk_eq_iff.mp h
    exact hinj i j g hg hgc
  have hsign : ∀ i, ∃ u : ℚˣ, f (x i) = u • f (y (o i)) := fun i => by
    rcases hsame (x i) (hx i) ⟨hmem i, hess i⟩ with e | e
    · exact ⟨1, by rw [one_smul]; exact e⟩
    · exact ⟨-1, by rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]; exact e⟩
  choose u hu using hsign
  rw [funext hu]
  exact (hy.comp o ho).units_smul u

end StableMappingClass.Chord
