/-
The normal form of a tagged triangulation.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Tagged triangulations are triangulations with changed tags

The tagged arcs of a triangulation form a tagged triangulation, and every tagged triangulation
becomes of this kind when the tags are changed at the punctures where all are notched.  The
triangulation so found is the associated one, `T°`.  Another way to write a tagged triangulation
as a triangulation with changed tags differs by exchanges of loops with the arcs they enclose.

* `ArcSystem.IsTriangulation.image_tag`.
* `ArcSystem.unanimous`, `IsTaggedTriangulation.exists_image_tag`.
* `ArcSystem.IsAssociated`, `isAssociated_iff`, `exists_isAssociated`.
* `ArcSystem.exists_perm_of_toggle_tag_eq`.
-/

open Set

namespace MarkedSurface.ArcSystem

variable {A V : Type*} {S : ArcSystem A V} {X X' : Set A} {T : Set S.Tagged}

/-- Two arcs of a triangulation are compatible. -/
theorem IsTriangulation.compatible (h : S.IsTriangulation X) {c d : A} (hc : c ∈ X) (hd : d ∈ X) :
    S.Compatible c d := by
  by_cases e : c = d
  · exact e ▸ S.compatible_refl c
  · exact h.1 hc hd e

/-- Two tagged arcs of a tagged triangulation are compatible. -/
theorem IsTaggedTriangulation.compatible (h : S.IsTaggedTriangulation T) {α β : S.Tagged}
    (hα : α ∈ T) (hβ : β ∈ T) : α.Compatible β := by
  by_cases e : α = β
  · exact e ▸ Tagged.compatible_refl α
  · exact h.1 hα hβ e

/-- A triangulation with a loop contains the enclosed arc, the only one at the enclosed
puncture. -/
theorem IsTriangulation.enclosed (h : S.IsTriangulation X) {l a : A} {b : V} (hl : S.IsLoop l a b)
    (hlX : l ∈ X) : a ∈ X ∧ ∀ c ∈ X, b ∈ S.ends c → c = a := by
  refine ⟨h.2 a fun c hc => ?_, fun c hc hb => ?_⟩
  · by_cases e : c = a
    · exact e ▸ S.compatible_refl c
    · exact S.compatible_symm ((S.compatible_loop_iff hl e).1 (h.compatible hc hlX)).1
  · by_contra e
    exact ((S.compatible_loop_iff hl e).1 (h.compatible hc hlX)).2 hb

/-- An arc alone at one of its two ends has the loop around it in the triangulation. -/
theorem IsTriangulation.loop_mem (h : S.IsTriangulation X) {l a : A} {b : V} (hl : S.IsLoop l a b)
    (ha : a ∈ X) (hb : ∀ c ∈ X, b ∈ S.ends c → c = a) : l ∈ X := by
  refine h.2 l fun c hc => ?_
  by_cases e : c = a
  · exact e ▸ S.compatible_of_isLoop hl
  · exact S.compatible_symm
      ((S.compatible_loop_iff hl e).2 ⟨h.compatible hc ha, fun hb' => e (hb c hc hb')⟩)

/-- The tagged arc of an arc is notched at one end at most. -/
theorem subsingleton_notched_tag (c : A) : (S.tag c).notched.Subsingleton := by
  by_cases h : S.IsEnclosing c
  · obtain ⟨a, b, h⟩ := h
    rw [(tag_of_isLoop h).2]
    exact subsingleton_singleton
  · rw [(tag_of_not_isEnclosing h).2]
    exact subsingleton_empty

/-- A plain tagged arc is the tagged arc of its arc. -/
theorem tagged_eq_tag {α : S.Tagged} (h : α.notched = ∅) : S.tag α.arc = α :=
  Tagged.ext (tag_of_not_isEnclosing α.not_isEnclosing).1
    ((tag_of_not_isEnclosing α.not_isEnclosing).2.trans h.symm)

/-- An arc notched at one end is the tagged arc of the loop around it there. -/
theorem tagged_eq_tag_of_isLoop {α : S.Tagged} {l : A} {b : V} (h : S.IsLoop l α.arc b)
    (hn : α.notched = {b}) : S.tag l = α :=
  Tagged.ext (tag_of_isLoop h).1 ((tag_of_isLoop h).2.trans hn.symm)

/-- An arc whose tagged arc is plain keeps its arc. -/
theorem arc_eq_of_notched_tag_eq_empty {c : A} (h : (S.tag c).notched = ∅) :
    (S.tag c).arc = c := by
  by_cases hc : S.IsEnclosing c
  · obtain ⟨a, b, hc⟩ := hc
    rw [(tag_of_isLoop hc).2] at h
    exact absurd h (singleton_ne_empty b)
  · exact (tag_of_not_isEnclosing hc).1

/-- An arc whose tagged arc is notched at `q` is the loop at `q` around the arc of that tagged
arc. -/
theorem isLoop_of_mem_notched_tag {c : A} {q : V} (h : q ∈ (S.tag c).notched) :
    S.IsLoop c (S.tag c).arc q := by
  by_cases hc : S.IsEnclosing c
  · obtain ⟨a, b, hc⟩ := hc
    rw [(tag_of_isLoop hc).2, mem_singleton_iff] at h
    rwa [(tag_of_isLoop hc).1, h]
  · rw [(tag_of_not_isEnclosing hc).2] at h
    exact absurd h (notMem_empty q)

/-- The tagged arcs of a triangulation form a tagged triangulation. -/
theorem IsTriangulation.image_tag (h : S.IsTriangulation X) :
    S.IsTaggedTriangulation (S.tag '' X) := by
  refine ⟨?_, fun α hα => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ -
    exact compatible_tag (h.compatible hc hd)
  have hmem : ∀ d ∈ X, α.Compatible (S.tag d) := fun d hd => hα _ (mem_image_of_mem _ hd)
  -- the arc without tags lies in the triangulation
  have harc : α.arc ∈ X := h.2 _ fun d hd => by
    by_cases hde : S.IsEnclosing d
    · obtain ⟨a, b, hl⟩ := hde
      obtain ⟨e1, e2⟩ := tag_of_isLoop hl
      have ha := hmem a (h.enclosed hl hd).1
      have hd' := hmem d hd
      obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing (not_isEnclosing_of_isLoop hl)
      by_cases e : α.arc = a
      · exact e ▸ S.compatible_symm (S.compatible_of_isLoop hl)
      · refine (S.compatible_loop_iff hl e).2 ⟨e1 ▸ hd'.1, fun hb => ?_⟩
        have t1 := ha.2.1 (by rwa [f1]) b hb (by rw [f1]; exact mem_ends_of_isLoop hl)
        have t2 := hd'.2.1 (by rwa [e1]) b hb (by rw [e1]; exact mem_ends_of_isLoop hl)
        simp only [f2, e2, mem_singleton_iff, mem_empty_iff_false] at t1 t2
        tauto
    · exact (tag_of_not_isEnclosing hde).1 ▸ (hmem d hd).1
  obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing α.not_isEnclosing
  rcases eq_empty_or_nonempty α.notched with hn | ⟨q, hq⟩
  · exact ⟨α.arc, harc, tagged_eq_tag hn⟩
  obtain ⟨hqe, hqP⟩ := α.notched_subset hq
  obtain ⟨p, hp, hp'⟩ := (hmem _ harc).2.2 f1.symm
  rw [f2] at hp'
  simp only [mem_empty_iff_false, iff_false] at hp'
  have hne : p ≠ q := fun e => hp' (e ▸ hq)
  obtain ⟨l, hl⟩ := S.exists_isLoop hqP hqe hp hne
  have hlX : l ∈ X := h.loop_mem hl harc fun c hc hqc => by
    by_contra e
    have hqn : q ∉ (S.tag c).notched := not_mem_notched_tag hqc
    by_cases ea : (S.tag c).arc = α.arc
    · -- a loop around the same arc and its other end
      by_cases hce : S.IsEnclosing c
      · obtain ⟨a, b, hcl⟩ := hce
        obtain ⟨e1, e2⟩ := tag_of_isLoop hcl
        obtain ⟨r, hr, hr'⟩ := (hmem c hc).2.2 ea.symm
        rw [e2, mem_singleton_iff] at hr' hqn
        have hb : b ∈ S.ends α.arc := ea ▸ e1.symm ▸ mem_ends_of_isLoop hcl
        obtain ⟨u, v, huv⟩ := S.exists_ends_eq α.arc
        have hpq : ∀ x ∈ S.ends α.arc, x = p ∨ x = q := by
          rw [huv] at hp hqe ⊢
          simp only [mem_insert_iff, mem_singleton_iff] at hp hqe ⊢
          rintro x (rfl | rfl) <;> rcases hp with rfl | rfl <;> rcases hqe with rfl | rfl <;>
              simp_all
        rcases hpq b hb with rfl | rfl
        · rcases hpq r hr with rfl | rfl
          · exact hp' (hr'.2 rfl)
          · exact hqn (hr'.1 hq)
        · exact hqn rfl
      · exact e ((tag_of_not_isEnclosing hce).1 ▸ ea)
    · exact hqn (((hmem c hc).2.1 (Ne.symm ea) q hqe (ends_subset_ends_tag c hqc)).1 hq)
  refine ⟨l, hlX, tagged_eq_tag_of_isLoop hl ?_⟩
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hq)
  obtain ⟨-, r, hr, hends, -⟩ := S.ends_of_isLoop hl
  have hpr : p = r := by
    rw [hends] at hp
    exact hp.resolve_right fun e => hne e
  have hxe := (α.notched_subset hx).1
  rw [hends] at hxe
  rcases hxe with rfl | hx'
  · exact absurd (hpr ▸ hx) hp'
  · exact hx'

variable (S) in
/-- The punctures at which some tag, and then every tag, of the tagged arcs is notched. -/
def unanimous (T : Set S.Tagged) : Set V :=
  {q | (∃ α ∈ T, q ∈ α.notched) ∧ ∀ α ∈ T, q ∈ S.ends α.arc → q ∈ α.notched}

/-- With no puncture where all tags are notched, every notched tag has a plain partner, and the
tagged arc is that of an arc. -/
theorem IsTaggedTriangulation.exists_partner (h : S.IsTaggedTriangulation T)
    (hu : S.unanimous T = ∅) {α : S.Tagged} (hα : α ∈ T) {b : V} (hb : b ∈ α.notched) :
    ∃ β ∈ T, β.arc = α.arc ∧ β.notched = ∅ ∧ α.notched = {b} ∧
      ∃ l, S.IsLoop l α.arc b := by
  have plain : ∀ q ∈ α.notched, ∃ β ∈ T, q ∈ S.ends β.arc ∧ q ∉ β.notched := fun q hq => by
    by_contra hne
    push Not at hne
    exact eq_empty_iff_forall_notMem.1 hu q ⟨⟨α, hα, hq⟩, hne⟩
  obtain ⟨β, hβ, hβe, hβn⟩ := plain b hb
  obtain ⟨hbe, hbP⟩ := α.notched_subset hb
  have hcomp := h.compatible hα hβ
  have harc : α.arc = β.arc := by
    by_contra e
    exact hβn ((hcomp.2.1 e b hbe hβe).1 hb)
  obtain ⟨p, hp, hpiff⟩ := hcomp.2.2 harc
  have hpb : p ≠ b := fun e => hβn (e ▸ (hpiff.1 (e ▸ hb)))
  obtain ⟨l, hl⟩ := S.exists_isLoop hbP hbe hp hpb
  obtain ⟨-, r, hr, hends, -⟩ := S.ends_of_isLoop hl
  have hpr : p = r := by
    rw [hends] at hp
    exact hp.resolve_right hpb
  subst hpr
  have hmem : ∀ x ∈ S.ends α.arc, x = p ∨ x = b := fun x hx => by
    rw [hends] at hx
    exact hx
  have hpn : p ∉ α.notched := by
    intro hpn
    obtain ⟨γ, hγ, hγe, hγn⟩ := plain p hpn
    have hγα := h.compatible hγ hα
    have ha : γ.arc = α.arc := by
      by_contra e
      exact hγn ((hγα.2.1 e p hγe hp).2 hpn)
    obtain ⟨x, hx, hxi⟩ := hγα.2.2 ha
    have hγb : b ∈ γ.notched := by
      rcases hmem x (ha ▸ hx) with rfl | rfl
      · exact absurd (hxi.2 hpn) hγn
      · exact hxi.2 hb
    obtain ⟨y, hy, hyi⟩ := (h.compatible hγ hβ).2.2 (ha.trans harc)
    rcases hmem y (ha ▸ hy) with rfl | rfl
    · exact hγn (hyi.2 (hpiff.1 hpn))
    · exact hβn (hyi.1 hγb)
  refine ⟨β, hβ, harc.symm, eq_empty_iff_forall_notMem.2 fun x hx => ?_,
    Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hb), l, hl⟩
  · rcases hmem x (harc ▸ (β.notched_subset hx).1) with rfl | rfl
    · exact hpn (hpiff.2 hx)
    · exact hβn hx
  · rcases hmem x (α.notched_subset hx).1 with rfl | rfl
    · exact absurd hx hpn
    · rfl

/-- With no puncture where all tags are notched, a tagged triangulation is that of a
triangulation. -/
theorem IsTaggedTriangulation.exists_image_tag (h : S.IsTaggedTriangulation T)
    (hu : S.unanimous T = ∅) : ∃ X, S.IsTriangulation X ∧ T = S.tag '' X := by
  have hrange : ∀ α ∈ T, ∃ c, S.tag c = α := fun α hα => by
    rcases eq_empty_or_nonempty α.notched with hn | ⟨b, hb⟩
    · exact ⟨α.arc, tagged_eq_tag hn⟩
    · obtain ⟨β, -, -, -, hn, l, hl⟩ := h.exists_partner hu hα hb
      exact ⟨l, tagged_eq_tag_of_isLoop hl hn⟩
  refine ⟨S.tag ⁻¹' T, ⟨fun c hc d hd hcd => ?_, fun c hc => h.2 _ fun β hβ => ?_⟩,
    (image_preimage_eq_of_subset hrange).symm⟩
  · have hplain : ∀ {l a : A} {b : V}, S.IsLoop l a b → S.tag l ∈ T → S.tag a ∈ T := by
      intro l a b hl hlT
      obtain ⟨e1, e2⟩ := tag_of_isLoop hl
      obtain ⟨β, hβ, h1, h2, -⟩ := h.exists_partner hu hlT (b := b) (by simp [e2])
      rw [e1] at h1
      exact h1 ▸ (tagged_eq_tag h2).symm ▸ hβ
    -- a loop of the family and another arc of the family
    have key : ∀ {l a e : A} {b : V}, S.IsLoop l a b → S.tag l ∈ T → S.tag e ∈ T → e ≠ a →
        e ≠ l → ¬ S.IsEnclosing e → S.Compatible e l := by
      intro l a e b hl hlT heT hea _ hen
      obtain ⟨e1, e2⟩ := tag_of_isLoop hl
      obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing hen
      have hc := h.compatible heT hlT
      refine (S.compatible_loop_iff hl hea).2 ⟨f1 ▸ e1 ▸ hc.1, fun hb => ?_⟩
      have := hc.2.1 (by rw [f1, e1]; exact hea) b (by rwa [f1])
        (by rw [e1]; exact mem_ends_of_isLoop hl)
      simp [f2, e2] at this
    by_cases hce : S.IsEnclosing c
    · obtain ⟨a, b, hl⟩ := hce
      by_cases hde : S.IsEnclosing d
      · obtain ⟨a', b', hl'⟩ := hde
        obtain ⟨e1, e2⟩ := tag_of_isLoop hl
        obtain ⟨e1', e2'⟩ := tag_of_isLoop hl'
        obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing (not_isEnclosing_of_isLoop hl)
        obtain ⟨f1', f2'⟩ := tag_of_not_isEnclosing (not_isEnclosing_of_isLoop hl')
        have hne : a ≠ a' := by
          intro e
          subst e
          obtain ⟨x, hx, hxi⟩ := (h.compatible hc hd).2.2 (e1.trans e1'.symm)
          obtain ⟨-, p, hp, hends, -⟩ := S.ends_of_isLoop hl
          obtain ⟨-, p', hp', hends', -⟩ := S.ends_of_isLoop hl'
          have hbb : b ≠ b' := fun e => hcd (S.isLoop_unique hl (e ▸ hl'))
          have hb' : b' = p := by
            have := mem_ends_of_isLoop hl'
            rw [hends] at this
            exact this.resolve_right fun e => hbb e.symm
          rw [e1, hends] at hx
          rw [e2, e2', mem_singleton_iff, mem_singleton_iff] at hxi
          rcases hx with rfl | rfl
          · exact hp (hxi.2 hb'.symm)
          · exact hbb (hxi.1 rfl)
        -- the two plain partners separate the punctures from the other arc
        have sep : ∀ {x y : A} {z : V}, x ≠ y → S.tag x ∈ T → (S.tag x).notched = ∅ →
            (S.tag x).arc = x → ∀ {u : A}, S.IsLoop u y z → S.tag u ∈ T → z ∉ S.ends x := by
          intro x y z hxy hx hxn hxa u hu huT hz
          obtain ⟨g1, g2⟩ := tag_of_isLoop hu
          have := (h.compatible hx huT).2.1 (by rw [hxa, g1]; exact hxy) z (by rwa [hxa])
            (by rw [g1]; exact mem_ends_of_isLoop hu)
          simp [hxn, g2] at this
        have ha := hplain hl hc
        have ha' := hplain hl' hd
        have hb'a : b' ∉ S.ends a := sep hne ha f2 f1 hl' hd
        have hba' : b ∉ S.ends a' := sep hne.symm ha' f2' f1' hl hc
        have had : S.Compatible a d :=
          (S.compatible_loop_iff hl' hne).2 ⟨by
            have := (h.compatible ha ha').1
            rwa [f1, f1'] at this, hb'a⟩
        have hda : d ≠ a := fun e => not_isEnclosing_of_isLoop hl ⟨a', b', e ▸ hl'⟩
        exact S.compatible_symm ((S.compatible_loop_iff hl hda).2
          ⟨S.compatible_symm had, fun hb => hba' (ends_subset_of_isLoop hl' hb)⟩)
      · by_cases e : d = a
        · exact e ▸ S.compatible_of_isLoop hl
        · exact S.compatible_symm (key hl hc hd e (Ne.symm hcd) hde)
    · by_cases hde : S.IsEnclosing d
      · obtain ⟨a', b', hl'⟩ := hde
        by_cases e : c = a'
        · exact e ▸ S.compatible_symm (S.compatible_of_isLoop hl')
        · exact key hl' hd hc e hcd hce
      · have := (h.compatible hc hd).1
        rwa [(tag_of_not_isEnclosing hce).1, (tag_of_not_isEnclosing hde).1] at this
  · obtain ⟨d, rfl⟩ := hrange β hβ
    exact compatible_tag (hc d hβ)

/-- After the tags are changed where all are notched, none is notched everywhere. -/
theorem unanimous_image_toggle_unanimous (T : Set S.Tagged) :
    S.unanimous (Tagged.toggle (S.unanimous T) '' T) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro q ⟨⟨_, ⟨α, hα, rfl⟩, hn⟩, hall⟩
  rw [Tagged.mem_notched_toggle] at hn
  by_cases hq : q ∈ S.unanimous T
  · exact hn.2 (by simp [hq, hq.2 α hα hn.1.1])
  · refine hq ⟨⟨α, hα, by tauto⟩, fun β hβ hβe => ?_⟩
    have := (Tagged.mem_notched_toggle.1
      (hall _ (mem_image_of_mem _ hβ) (by rwa [Tagged.arc_toggle]))).2
    tauto

/-- Every tagged triangulation is a triangulation with the tags changed at the punctures where
all tags are notched. -/
theorem IsTaggedTriangulation.exists_toggle_image_tag (h : S.IsTaggedTriangulation T) :
    ∃ X, S.IsTriangulation X ∧ Tagged.toggle (S.unanimous T) '' T = S.tag '' X :=
  (h.image_toggle _).exists_image_tag (unanimous_image_toggle_unanimous T)

section Labelled

variable {ι : Type*}

variable (S) in
/-- The notched ends of the tagged arc labelled `i` at which another of the family is plain. -/
def paired (T : ι → S.Tagged) (i : ι) : Set V :=
  {b | b ∈ (T i).notched ∧ ∃ j, b ∈ S.ends (T j).arc ∧ b ∉ (T j).notched}

variable (S) in
/-- The arcs associated with labelled tagged arcs: a tagged arc with a paired notch gives the loop
around it. -/
def IsAssociated (T : ι → S.Tagged) (T₀ : ι → A) : Prop :=
  ∀ i, (S.paired T i = ∅ → T₀ i = (T i).arc) ∧
    ∀ b ∈ S.paired T i, S.IsLoop (T₀ i) (T i).arc b

/-- The paired notches are the tags left after the change where all are notched. -/
theorem paired_eq (T : ι → S.Tagged) (i : ι) :
    S.paired T i = ((T i).toggle (S.unanimous (range T))).notched := by
  ext b
  rw [Tagged.mem_notched_toggle]
  constructor
  · rintro ⟨hb, j, hj, hjn⟩
    refine ⟨(T i).notched_subset hb, fun hiff => hjn ?_⟩
    exact (hiff.1 hb).2 _ ⟨j, rfl⟩ hj
  · rintro ⟨⟨hbe, hbP⟩, hiff⟩
    by_cases hu : b ∈ S.unanimous (range T)
    · exact absurd (by simp [hu, hu.2 _ ⟨i, rfl⟩ hbe]) hiff
    · have hbn : b ∈ (T i).notched := by tauto
      refine ⟨hbn, ?_⟩
      by_contra hne
      push Not at hne
      exact hu ⟨⟨_, ⟨i, rfl⟩, hbn⟩, fun β ⟨j, hj⟩ hβ => hj ▸ hne j (hj ▸ hβ)⟩

/-- The associated arcs are those whose tagged arcs the change of tags gives. -/
theorem isAssociated_iff {T : ι → S.Tagged} (h : S.IsTaggedTriangulation (range T)) {T₀ : ι → A} :
    S.IsAssociated T T₀ ↔
      ∀ i, S.tag (T₀ i) = (T i).toggle (S.unanimous (range T)) := by
  obtain ⟨X, -, hX⟩ := h.exists_toggle_image_tag
  refine forall_congr' fun i => ?_
  obtain ⟨c, -, hc⟩ := hX ▸ mem_image_of_mem (Tagged.toggle (S.unanimous (range T)))
    (mem_range_self i)
  have harc : (S.tag c).arc = (T i).arc := by rw [hc, Tagged.arc_toggle]
  rw [paired_eq, ← hc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_empty_or_nonempty (S.tag c).notched with hn | ⟨b, hb⟩
    · rw [h1 hn, ← harc, tagged_eq_tag hn]
    · refine tagged_eq_tag_of_isLoop (harc ▸ h2 b hb) ?_
      exact (subsingleton_notched_tag c).eq_singleton_of_mem hb
  · intro he
    rw [← tag_injective he] at harc ⊢
    exact ⟨fun hn => (arc_eq_of_notched_tag_eq_empty hn).symm.trans harc,
      fun b hb => harc ▸ isLoop_of_mem_notched_tag hb⟩

/-- The associated arcs of a labelled tagged triangulation are one labelled triangulation. -/
theorem exists_isAssociated {T : ι → S.Tagged} (hinj : Function.Injective T)
    (h : S.IsTaggedTriangulation (range T)) :
    ∃ T₀, S.IsAssociated T T₀ ∧ Function.Injective T₀ ∧ S.IsTriangulation (range T₀) ∧
      ∀ T₁, S.IsAssociated T T₁ → T₁ = T₀ := by
  obtain ⟨X, hX, he⟩ := h.exists_toggle_image_tag
  have hmem : ∀ i, ∃ c ∈ X, S.tag c = (T i).toggle (S.unanimous (range T)) := fun i =>
    (Set.ext_iff.1 he _).1 (mem_image_of_mem _ (mem_range_self i))
  choose T₀ hT₀ htag using hmem
  refine ⟨T₀, (isAssociated_iff h).2 htag,
    fun i j e => hinj (Tagged.toggle_injective (S.unanimous (range T)) ?_), ?_,
    fun T₁ h₁ => funext fun i => tag_injective (S := S) ?_⟩
  · rw [← htag i, ← htag j, e]
  · convert hX
    refine Subset.antisymm (range_subset_iff.2 hT₀) fun c hc => ?_
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := he.symm ▸ mem_image_of_mem S.tag hc
    exact ⟨i, tag_injective ((htag i).trans hi)⟩
  · rw [(isAssociated_iff h).1 h₁ i, htag]

/-- Two triangulations that give the same tagged arcs up to a change of tags have corresponding
arcs that are equal, or a loop and the arc it encloses. -/
theorem eq_or_isLoop_of_toggle_tag_eq (hX : S.IsTriangulation X) (hX' : S.IsTriangulation X')
    {ρ : Set V} (he : Tagged.toggle ρ '' (S.tag '' X) = S.tag '' X') {c c' : A} (hc : c ∈ X)
    (hcc : (S.tag c).toggle ρ = S.tag c') :
    c' ∈ X ∧ (c' = c ∨ ∃ b, S.IsLoop c c' b ∨ S.IsLoop c' c b) := by
  have himg : ∀ d ∈ X, ∃ d' ∈ X', S.tag d' = (S.tag d).toggle ρ := fun d hd =>
    (Set.ext_iff.1 he _).1 (mem_image_of_mem _ (mem_image_of_mem _ hd))
  have hc' : c' ∈ X' := by
    obtain ⟨d, hd, e⟩ := himg c hc
    exact tag_injective (hcc.symm.trans e.symm) ▸ hd
  have harc : (S.tag c).arc = (S.tag c').arc := by rw [← hcc, Tagged.arc_toggle]
  have hnot : ∀ q, q ∈ (S.tag c').notched ↔
      (q ∈ S.ends (S.tag c).arc ∧ S.puncture q) ∧ ¬ (q ∈ (S.tag c).notched ↔ q ∈ ρ) := fun q => by
    rw [← hcc, Tagged.mem_notched_toggle]
  by_cases hce : S.IsEnclosing c
  · obtain ⟨a, b, hl⟩ := hce
    obtain ⟨e1, e2⟩ := tag_of_isLoop hl
    have ha := (hX.enclosed hl hc).1
    by_cases hce' : S.IsEnclosing c'
    · obtain ⟨a', b', hl'⟩ := hce'
      obtain ⟨e1', e2'⟩ := tag_of_isLoop hl'
      have haa : a' = a := by rw [← e1', ← harc, e1]
      subst haa
      by_cases hbb : b' = b
      · exact ⟨S.isLoop_unique hl' (hbb ▸ hl) ▸ hc, Or.inl (S.isLoop_unique hl' (hbb ▸ hl))⟩
      · obtain ⟨d', -, hd'⟩ := himg a' ha
        obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing (not_isEnclosing_of_isLoop hl)
        have h1 := (hnot b').1 (by simp [e2'])
        have h2 : ¬ ((b ∈ S.ends (S.tag c).arc ∧ S.puncture b) ∧
            ¬ (b ∈ (S.tag c).notched ↔ b ∈ ρ)) := fun hb => by
          have := (hnot b).2 hb
          rw [e2', mem_singleton_iff] at this
          exact hbb this.symm
        simp only [e1, e2, mem_singleton_iff, hbb, mem_ends_of_isLoop hl,
          (S.ends_of_isLoop hl).1, true_and, false_iff, not_not, true_iff] at h1 h2
        refine absurd (subsingleton_notched_tag (S := S) d' (x := b') ?_ (y := b) ?_) hbb <;>
          rw [hd', Tagged.mem_notched_toggle, f1, f2]
        · exact ⟨h1.1, by simpa using h1.2⟩
        · exact ⟨⟨mem_ends_of_isLoop hl, (S.ends_of_isLoop hl).1⟩, by simpa using h2⟩
    · have : c' = a := by rw [← (tag_of_not_isEnclosing hce').1, ← harc, e1]
      exact this ▸ ⟨ha, Or.inr ⟨b, Or.inl hl⟩⟩
  · obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing hce
    by_cases hce' : S.IsEnclosing c'
    · obtain ⟨a', b, hl⟩ := hce'
      obtain ⟨e1', e2'⟩ := tag_of_isLoop hl
      have haa : a' = c := by rw [← e1', ← harc, f1]
      subst haa
      refine ⟨hX.loop_mem hl hc fun d hd hbd => ?_, Or.inr ⟨b, Or.inr hl⟩⟩
      by_contra hdc
      have hbρ : b ∈ ρ := by
        have := ((hnot b).1 (by simp [e2'])).2
        simpa [f2] using this
      obtain ⟨d', hd', htd⟩ := himg d hd
      have hbn : b ∈ (S.tag d').notched := by
        rw [htd, Tagged.mem_notched_toggle]
        exact ⟨⟨ends_subset_ends_tag d hbd, (S.ends_of_isLoop hl).1⟩,
          by simp [not_mem_notched_tag hbd, hbρ]⟩
      have hld := isLoop_of_mem_notched_tag hbn
      have hdd : d' ≠ c' := fun e => hdc
        (tag_injective (Tagged.toggle_injective ρ (by rw [← htd, e, ← hcc])))
      set a'' := (S.tag d').arc with ha''
      have hda : d' ≠ a' := fun e => not_isEnclosing_of_isLoop hl ⟨a'', b, e ▸ hld⟩
      obtain ⟨h1, -⟩ := (S.compatible_loop_iff hl hda).1 (hX'.compatible hd' hc')
      by_cases hne : a' = a''
      · exact hdd (S.isLoop_unique hld (hne ▸ hl))
      · exact ((S.compatible_loop_iff hld hne).1 (S.compatible_symm h1)).2
          (mem_ends_of_isLoop hl)
    · have : c' = c := by rw [← (tag_of_not_isEnclosing hce').1, ← harc, f1]
      exact ⟨this.symm ▸ hc, Or.inl this⟩

/-- Two ways to write labelled tagged arcs as triangulations with changed tags differ by a
renumbering that exchanges loops with the arcs they enclose. -/
theorem exists_perm_of_toggle_tag_eq [Finite ι] {T₁ T₂ : ι → A} {σ τ : Set V}
    (hinj : Function.Injective T₁) (hinj' : Function.Injective T₂)
    (h₁ : S.IsTriangulation (range T₁)) (h₂ : S.IsTriangulation (range T₂))
    (he : ∀ i, (S.tag (T₁ i)).toggle σ = (S.tag (T₂ i)).toggle τ) :
    ∃ e : Equiv.Perm ι, (∀ i, T₂ i = T₁ (e i)) ∧
      ∀ i, e i = i ∨ ∃ b, S.IsLoop (T₁ i) (T₁ (e i)) b ∨ S.IsLoop (T₁ (e i)) (T₁ i) b := by
  have hρ : ∀ i, (S.tag (T₁ i)).toggle (symmDiff σ τ) = S.tag (T₂ i) := fun i => by
    rw [← Tagged.toggle_toggle, he i, Tagged.toggle_self]
  have himg : Tagged.toggle (symmDiff σ τ) '' (S.tag '' range T₁) = S.tag '' range T₂ := by
    simp only [← range_comp]
    exact congrArg range (funext hρ)
  choose hmem hcase using fun i =>
    eq_or_isLoop_of_toggle_tag_eq h₁ h₂ himg (mem_range_self i) (hρ i)
  choose f hf using hmem
  have hfi : Function.Injective f := fun i j e => hinj' (by rw [← hf i, ← hf j, e])
  refine ⟨Equiv.ofBijective f hfi.bijective_of_finite, fun i => (hf i).symm, fun i => ?_⟩
  show f i = i ∨ ∃ b, S.IsLoop (T₁ i) (T₁ (f i)) b ∨ S.IsLoop (T₁ (f i)) (T₁ i) b
  rw [hf i]
  exact (hcase i).imp_left fun e => hinj ((hf i).trans e)

end Labelled

end MarkedSurface.ArcSystem
