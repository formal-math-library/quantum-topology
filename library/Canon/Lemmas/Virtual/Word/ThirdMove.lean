/-
The third move of signed Gauss codes as a move of virtual link diagrams.
-/
import Canon.Lemmas.Virtual.Word.Adjacent
import Canon.Lemmas.Virtual.Word.Flip

/-!
# The third move of codes is a move of diagrams

Every triangle of a signed Gauss code bounds a face of a virtual link diagram with this code, or it
does so after the exchange of passages.  The diagram is a closed virtual braid.  If the three
strands run past the triangle in one direction, its three letters are one side of a braid relation;
if they run around the triangle, they are the only letters at the first position.

## Main results

* `Virtual.exists_equivalent_of_isTriangle`: diagrams with the codes before and after the move that
  represent the same virtual link.
-/

open Equiv Diagram Reidemeister

namespace Virtual

namespace NamedWord

variable {C : Type*} [Finite C] {G : GaussCode C}

/-- Three strands of a code that run as in a braid relation: the code has a picture in which no
virtual crossing lies between the three crossings. -/
theorem exists_picture_braid {c₁ c₂ c₃ : C} {s₁ s₂ s₃ : Bool} (hs₁ : G.sgn c₁ = s₁)
    (hs₂ : G.sgn c₂ = s₂) (hs₃ : G.sgn c₃ = s₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1 : G.nxt (c₁, !s₁) = (c₂, !s₂)) (h2 : G.nxt (c₁, s₁) = (c₃, !s₃))
    (h3 : G.nxt (c₂, s₂) = (c₃, s₃)) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e ∧
      (gaussOfPD X.code X.orientation).nxt ((e c₁).1, !s₁) = ((e c₂).1, !s₂) ∧
      (gaussOfPD X.code X.orientation).nxt ((e c₁).1, s₁) = ((e c₃).1, !s₃) ∧
      (gaussOfPD X.code X.orientation).nxt ((e c₂).1, s₂) = ((e c₃).1, s₃) := by
  subst hs₁ hs₂ hs₃
  have : Nonempty C := ⟨c₁⟩
  obtain ⟨n, L, hL, e, he, hidx, -⟩ := exists_realisation_of_block (G := G) (p := 3)
    (B := [(0, some c₁), (1, some c₂), (0, some c₃)]) (by simp) (by simp [h12, h13, h23])
    (fun q hq => by interval_cases q <;> simp [first])
    (fun j hj c hc r => by
      rcases j with _ | _ | _ | j
      · obtain rfl : c₁ = c := Option.some.inj hc
        simp [first, h1, h2]
      · obtain rfl : c₂ = c := Option.some.inj hc
        simp [first, h3]
      · simp [first]
      · exact absurd hj (by simp))
  have e1 : (e c₁).1.val = 0 := hidx 0 (by simp) c₁ rfl
  have e2 : (e c₂).1.val = 1 := hidx 1 (by simp) c₂ rfl
  have e3 : (e c₃).1.val = 2 := hidx 2 (by simp) c₃ rfl
  have g1 := getElem_of_val_eq (lt_length (e c₁).1) e1 (by simp)
  have g2 := getElem_of_val_eq (lt_length (e c₂).1) e2 (by simp)
  have g3 := getElem_of_val_eq (lt_length (e c₃).1) e3 (by simp)
  refine ⟨_, e, he, nxt_closedCode_of_lt G.loops g1 g2 (q := 1) (Or.inr rfl) (Or.inl rfl)
    (by omega) fun m hm h h' => by omega, nxt_closedCode_of_lt G.loops g1 g3 (q := 0) (Or.inl rfl)
    (Or.inl rfl) (by omega) fun m hm h h' => ?_, nxt_closedCode_of_lt G.loops g2 g3 (q := 1)
    (Or.inl rfl) (Or.inr rfl) (by omega) fun m hm h h' => by omega⟩
  rw [getElem_of_val_eq hm (show m = 1 by omega) (by simp)]
  simp

/-- Three strands of a code that run around a triangle: the code has a picture in which no virtual
crossing lies between the three crossings. -/
theorem exists_picture_cycle {c₁ c₂ c₃ : C} {s₁ s₂ s₃ : Bool} (hs₁ : G.sgn c₁ = s₁)
    (hs₂ : G.sgn c₂ = s₂) (hs₃ : G.sgn c₃ = s₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1 : G.nxt (c₁, s₁) = (c₂, !s₂)) (h2 : G.nxt (c₂, s₂) = (c₃, !s₃))
    (h3 : G.nxt (c₃, s₃) = (c₁, !s₁)) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e ∧
      (gaussOfPD X.code X.orientation).nxt ((e c₁).1, s₁) = ((e c₂).1, !s₂) ∧
      (gaussOfPD X.code X.orientation).nxt ((e c₂).1, s₂) = ((e c₃).1, !s₃) ∧
      (gaussOfPD X.code X.orientation).nxt ((e c₃).1, s₃) = ((e c₁).1, !s₁) := by
  subst hs₁ hs₂ hs₃
  have : Nonempty C := ⟨c₁⟩
  obtain ⟨n, L, hL, e, he, hidx, hzero⟩ := exists_realisation_of_block (G := G) (p := 4)
    (B := [(0, some c₁), (1, none), (0, some c₂), (2, none), (1, none), (0, some c₃)]) (by simp)
    (by simp [h12, h13, h23])
    (fun q hq => by interval_cases q <;> simp [first, Equiv.swap_apply_def])
    (fun j hj c hc r => by
      rcases j with _ | _ | _ | _ | _ | _ | j
      · obtain rfl : c₁ = c := Option.some.inj hc
        simp [first, Equiv.swap_apply_def, h1]
      · exact absurd hc (by simp)
      · obtain rfl : c₂ = c := Option.some.inj hc
        simp [first, Equiv.swap_apply_def, h2]
      · exact absurd hc (by simp)
      · exact absurd hc (by simp)
      · simp [first]
      · exact absurd hj (by simp))
  have hcl : ∀ a ∈ L, 1 ≤ a.1 := hzero ⟨5, by simp, c₃, rfl, by simp [first], by
    simp [first, h3]⟩
  have e1 : (e c₁).1.val = 0 := hidx 0 (by simp) c₁ rfl
  have e2 : (e c₂).1.val = 2 := hidx 2 (by simp) c₂ rfl
  have e3 : (e c₃).1.val = 5 := hidx 5 (by simp) c₃ rfl
  have g1 := getElem_of_val_eq (lt_length (e c₁).1) e1 (by simp)
  have g2 := getElem_of_val_eq (lt_length (e c₂).1) e2 (by simp)
  have g3 := getElem_of_val_eq (lt_length (e c₃).1) e3 (by simp)
  refine ⟨_, e, he, nxt_closedCode_of_lt G.loops g1 g2 (q := 0) (Or.inl rfl) (Or.inl rfl)
    (by omega) fun m hm h h' => ?_, nxt_closedCode_of_lt G.loops g2 g3 (q := 0) (Or.inl rfl)
    (Or.inl rfl) (by omega) fun m hm h h' => ?_, nxt_closedCode_of_le G.loops g3 g1 (q := 0)
    (Or.inl rfl) (Or.inl rfl) (by omega) fun m hm h => ?_⟩
  · rw [getElem_of_val_eq hm (show m = 1 by omega) (by simp)]
    simp
  · obtain h | h : m = 3 ∨ m = 4 := by omega
    · rw [getElem_of_val_eq hm h (by simp)]
      simp
    · rw [getElem_of_val_eq hm h (by simp)]
      simp
  · rw [List.getElem_append_right (show 6 ≤ m by omega)]
    have hL' : ∀ a ∈ L, ¬ (0 = a.1 ∨ 0 = a.1 + 1) := fun a ha => by
      have := hcl a ha
      omega
    exact hL' _ (List.getElem_mem _)

end NamedWord

variable {C : Type*} [DecidableEq C] {G : GaussCode C} {x y z : C} {dT dM dB : Bool}

/-- A triangle after the exchange of its passages is a triangle with the opposite orders. -/
theorem isTriangle_triangleFlip (h : G.IsTriangle x y z dT dM dB) :
    (G.triangleFlip x y z).IsTriangle x y z (!dT) (!dM) (!dB) := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, h1, h2⟩ := h
  have hnxt : ∀ {r r' q q'}, GaussCode.triangleSwap x y z q = r →
      GaussCode.triangleSwap x y z r' = q' → G.nxt r = r' → (G.triangleFlip x y z).nxt q = q' := by
    rintro _ _ q _ rfl rfl rfl
    rfl
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ :
      GaussCode.triangleSwap x y z (x, true) = (y, true) ∧
      GaussCode.triangleSwap x y z (y, true) = (x, true) ∧
      GaussCode.triangleSwap x y z (x, false) = (z, true) ∧
      GaussCode.triangleSwap x y z (z, true) = (x, false) ∧
      GaussCode.triangleSwap x y z (y, false) = (z, false) ∧
      GaussCode.triangleSwap x y z (z, false) = (y, false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [GaussCode.triangleSwap, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm,
        hyz.symm]
  refine ⟨hxy, hxz, hyz, ?_, ?_, ?_, ?_, ?_⟩
  · cases dT
    · exact hnxt s2 s2 hT
    · exact hnxt s1 s1 hT
  · cases dM
    · exact hnxt s4 s4 hM
    · exact hnxt s3 s3 hM
  · cases dB
    · exact hnxt s6 s6 hB
    · exact hnxt s5 s5 hB
  · exact h1.trans (by cases dM <;> cases dB <;> rfl)
  · exact h2.trans (by cases dT <;> cases dB <;> rfl)

omit [DecidableEq C] in
/-- A triangle of a code whose sides pass no virtual crossing in a picture of the code is a triangle
of the code with all crossings. -/
theorem isTriangle_gaussOfPD {X : OrientedDiagram} {e : C ≃ X.ClassicalCrossing}
    (he : Arrow.diagramCode X = G.map e) (h : G.IsTriangle x y z dT dM dB)
    {N : Perm (X.code.Crossing × Bool)} (hN : (gaussOfPD X.code X.orientation).nxt = N)
    (hT : if dT then N ((e y).1, true) = ((e x).1, true) else N ((e x).1, true) = ((e y).1, true))
    (hM : if dM then N ((e z).1, true) = ((e x).1, false) else N ((e x).1, false) = ((e z).1, true))
    (hB : if dB then N ((e z).1, false) = ((e y).1, false)
      else N ((e y).1, false) = ((e z).1, false)) :
    (gaussOfPD X.code X.orientation).IsTriangle (e x).1 (e y).1 (e z).1 dT dM dB := by
  subst hN
  have hsgn : ∀ c, (gaussOfPD X.code X.orientation).sgn (e c).1 = G.sgn c := fun c => by
    have h : (Arrow.diagramCode X).sgn (e c) = (G.map e).sgn (e c) := by rw [he]
    rw [GaussCode.map_sgn, Equiv.symm_apply_apply] at h
    exact h
  have hne : ∀ {c c'}, c ≠ c' → (e c).1 ≠ (e c').1 := fun h h' => h (e.injective (Subtype.ext h'))
  exact ⟨hne h.1, hne h.2.1, hne h.2.2.1, hT, hM, hB, by rw [hsgn, hsgn]; exact h.2.2.2.2.2.2.1,
    by rw [hsgn, hsgn]; exact h.2.2.2.2.2.2.2⟩

omit [DecidableEq C] in
/-- Half of the triangles of a code bound a face of a picture of the code. -/
theorem exists_picture_triangle [Finite C] (h : G.IsTriangle x y z dT dM dB)
    (hs : G.sgn x = if dT then dM && dB else dM || dB) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e ∧
      (gaussOfPD X.code X.orientation).IsTriangle (e x).1 (e y).1 (e z).1 dT dM dB := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, h1, h2⟩ := id h
  cases dT <;> cases dM <;> cases dB <;> change G.sgn x = _ at hs <;>
    cases hy : G.sgn y <;> cases hz : G.sgn z <;> rw [hs] at h1 h2 <;> rw [hy] at h1 <;>
    rw [hz] at h2 <;> try exact absurd h1 (by decide)
  all_goals try exact absurd h2 (by decide)
  · obtain ⟨X, e, he, a, b, c⟩ := NamedWord.exists_picture_braid hs hy hz hxy hxz hyz hT hM hB
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl a b c⟩
  · obtain ⟨X, e, he, a, b, c⟩ := NamedWord.exists_picture_braid hs hz hy hxz hxy hyz.symm hM hT hB
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl b a c⟩
  · obtain ⟨X, e, he, a, b, c⟩ := NamedWord.exists_picture_cycle hs hy hz hxy hxz hyz hT hB hM
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl a c b⟩
  · obtain ⟨X, e, he, a, b, c⟩ :=
      NamedWord.exists_picture_braid hz hs hy hxz.symm hyz.symm hxy hM hB hT
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl c a b⟩
  · obtain ⟨X, e, he, a, b, c⟩ := NamedWord.exists_picture_braid hy hs hz hxy.symm hyz hxz hT hB hM
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl a c b⟩
  · obtain ⟨X, e, he, a, b, c⟩ := NamedWord.exists_picture_cycle hs hz hy hxz hxy hyz.symm hM hB hT
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl c a b⟩
  · obtain ⟨X, e, he, a, b, c⟩ :=
      NamedWord.exists_picture_braid hy hz hs hyz hxy.symm hxz.symm hB hT hM
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl b c a⟩
  · obtain ⟨X, e, he, a, b, c⟩ :=
      NamedWord.exists_picture_braid hz hy hs hyz.symm hxz.symm hxy.symm hB hM hT
    exact ⟨X, e, he, isTriangle_gaussOfPD he h rfl c b a⟩

/-- The exchange of passages after a renaming. -/
theorem triangleFlip_map {C' : Type*} [DecidableEq C'] (e : C ≃ C') :
    (G.map e).triangleFlip (e x) (e y) (e z) = (G.triangleFlip x y z).map e := by
  have hs : ∀ r : C' × Bool, GaussCode.triangleSwap (e x) (e y) (e z) r =
      Prod.map e id (GaussCode.triangleSwap x y z (e.symm r.1, r.2)) := fun r => by
    have hinj : Function.Injective (Prod.map e id : C × Bool → C' × Bool) :=
      e.injective.prodMap Function.injective_id
    have hr : r = Prod.map e id (e.symm r.1, r.2) :=
      Prod.ext (e.apply_symm_apply _).symm rfl
    conv_lhs => rw [hr]
    simp only [GaussCode.triangleSwap, Perm.mul_apply, ← hinj.swap_apply, Prod.map_apply, id]
  refine GaussCode.ext (Equiv.ext fun r => ?_) rfl rfl
  show GaussCode.triangleSwap (e x) (e y) (e z)
    ((G.map e).nxt (GaussCode.triangleSwap (e x) (e y) (e z) r)) = _
  have hmap : ∀ p : C × Bool, (G.map e).nxt (Prod.map e id p) = Prod.map e id (G.nxt p) := by
    simp [Prod.map]
  have hsymm : ∀ p : C × Bool, (e.symm (Prod.map e id p).1, (Prod.map e id p).2) = p := fun p =>
    Prod.ext (e.symm_apply_apply _) rfl
  rw [hs r, hmap, hs, hsymm]
  rfl

/-- The exchange of passages undoes itself. -/
theorem triangleFlip_triangleFlip (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (G.triangleFlip x y z).triangleFlip x y z = G := by
  have h : GaussCode.triangleSwap x y z * GaussCode.triangleSwap x y z = 1 := by
    nth_rw 1 [← GaussCode.triangleSwap_inv hxy hxz hyz]
    exact inv_mul_cancel (GaussCode.triangleSwap x y z)
  refine GaussCode.ext ?_ rfl rfl
  show GaussCode.triangleSwap x y z * (GaussCode.triangleSwap x y z * G.nxt *
    GaussCode.triangleSwap x y z) * GaussCode.triangleSwap x y z = G.nxt
  rw [mul_assoc, mul_assoc, mul_assoc, h, mul_one, ← mul_assoc, h, one_mul]

/-- **The third move of codes is a move of diagrams.**  For every triangle of a signed Gauss code
there are a diagram with this code and a diagram with the code after the exchange of passages that
represent the same virtual link. -/
theorem exists_equivalent_of_isTriangle [Finite C] (h : G.IsTriangle x y z dT dM dB) :
    ∃ (X Y : OrientedDiagram) (e : C ≃ X.ClassicalCrossing) (e' : C ≃ Y.ClassicalCrossing),
      Arrow.diagramCode X = G.map e ∧ Arrow.diagramCode Y = (G.triangleFlip x y z).map e' ∧
        X.Equivalent Y := by
  have key : ∀ {G : GaussCode C} {dT dM dB : Bool}, G.IsTriangle x y z dT dM dB →
      (G.sgn x = if dT then dM && dB else dM || dB) →
      ∃ (X Y : OrientedDiagram) (e : C ≃ X.ClassicalCrossing) (e' : C ≃ Y.ClassicalCrossing),
        Arrow.diagramCode X = G.map e ∧ Arrow.diagramCode Y = (G.triangleFlip x y z).map e' ∧
          X.Equivalent Y := by
    intro G dT dM dB h hs
    obtain ⟨X, e, he, hT⟩ := exists_picture_triangle h hs
    obtain ⟨Y, e', hF, hY⟩ := exists_flipsClassicalTriangle X hT
    rw [he, triangleFlip_map] at hY
    exact ⟨X, Y, e, e.trans e', he, hY, Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hF)))))⟩
  by_cases hs : G.sgn x = if dT then dM && dB else dM || dB
  · exact key h hs
  · obtain ⟨X, Y, e, e', hX, hY, hXY⟩ := key (isTriangle_triangleFlip h) (by
      show G.sgn x = _
      revert hs
      cases G.sgn x <;> cases dT <;> cases dM <;> cases dB <;> decide)
    rw [triangleFlip_triangleFlip h.1 h.2.1 h.2.2.1] at hY
    exact ⟨Y, X, e', e, hY, hX, hXY.symm _ _⟩

end Virtual
