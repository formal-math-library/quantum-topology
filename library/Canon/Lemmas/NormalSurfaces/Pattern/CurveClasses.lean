/-
The curves of a state are the adjacencies of its components.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Flags
import Canon.Lemmas.NormalSurfaces.Pattern.Sides

/-!
# Curves and adjacencies

A curve of a state on the boundary of a tetrahedron is a class of crossings under changing the end
and changing the face.  Two crossings lie on one curve exactly when they lie in one tetrahedron
and lead from one component of the state to one component of the other side.

## Main results

* `NormalSurfaces.State.sameCurve_iff`: that criterion.
-/

open StateCircles

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- The two crossings of one curve lead between the same components. -/
theorem conn_of_sameCurve {φ ψ : Q.Crossing} (h : circleSetoid Q.endPerm Q.sidePerm φ ψ) :
    ψ.tetrahedron = φ.tetrahedron ∧ Q.Conn φ.tetrahedron φ.near ψ.near ∧
      Q.dual.Conn φ.tetrahedron φ.far ψ.far := by
  induction h with
  | rel φ ψ h =>
    rcases h with rfl | rfl
    · obtain ⟨-, ht, -, hrel, hdual⟩ := φ.isOtherEnd_endFlip
      exact ⟨ht, Q.conn_of_rel hrel, Q.dual.conn_of_rel (a := φ.face) hdual⟩
    · exact ⟨rfl, Q.conn_refl φ.near_mem, Q.dual.conn_refl φ.far_notMem⟩
  | refl φ => exact ⟨rfl, Q.conn_refl φ.near_mem, Q.dual.conn_refl φ.far_notMem⟩
  | symm φ ψ _ ih =>
    obtain ⟨ht, h1, h2⟩ := ih
    exact ⟨ht.symm, ht ▸ h1.symm, ht ▸ h2.symm⟩
  | trans φ ψ χ _ _ ih ih' =>
    obtain ⟨ht, h1, h2⟩ := ih
    obtain ⟨ht', h1', h2'⟩ := ih'
    exact ⟨ht'.trans ht, h1.trans (ht ▸ h1'), h2.trans (ht ▸ h2')⟩

/-- A crossing with the regions of another is that crossing or its other end. -/
theorem Crossing.eq_or_eq_endFlip {φ ω : Q.Crossing} (ht : ω.tetrahedron = φ.tetrahedron)
    (ha : ω.face = φ.face) (hn : Q.rel (φ.tetrahedron, φ.face) φ.near ω.near)
    (hf : Q.dualRel (φ.tetrahedron, φ.face) φ.far ω.far) : ω = φ ∨ ω = φ.endFlip := by
  rcases eq_or_ne ω φ with h | h
  · exact Or.inl h
  · exact Or.inr (Crossing.IsOtherEnd.endFlip_eq ⟨h, ht, ha, hn, hf⟩).symm

/-- **Crossings of one curve** are those that lead between the same two components on the
boundary of one tetrahedron. -/
theorem sameCurve_iff {φ ψ : Q.Crossing} :
    circleSetoid Q.endPerm Q.sidePerm φ ψ ↔ ψ.tetrahedron = φ.tetrahedron ∧
      Q.Conn φ.tetrahedron φ.near ψ.near ∧ Q.dual.Conn φ.tetrahedron φ.far ψ.far := by
  classical
  refine ⟨conn_of_sameCurve, fun ⟨ht, hnear, hfar⟩ => ?_⟩
  obtain ⟨t, ha₀, p₀, r₀, hp₀, hr₀, hadj₀, hY₀, hX₀⟩ := ψ
  dsimp only at ht hnear hfar
  subst ht
  let C : Q.Crossing → Prop := circleSetoid Q.endPerm Q.sidePerm φ
  let hits : ∀ a, RimPoint N a → RimPoint N a → Prop := fun a x y => ∃ χ : Q.Crossing, C χ ∧
    χ.tetrahedron = φ.tetrahedron ∧ χ.face = a ∧
      Q.rel (φ.tetrahedron, a) χ.near x.1 ∧ Q.dualRel (φ.tetrahedron, a) χ.far y.1
  -- a crossing is hit exactly when it lies on the curve
  have hiff : ∀ ω : Q.Crossing, ω.tetrahedron = φ.tetrahedron →
      (hits ω.face ⟨ω.near, ω.onFace_near⟩ ⟨ω.far, ω.onFace_far⟩ ↔ C ω) := by
    intro ω hω
    constructor
    · rintro ⟨χ, hC, hχ, hχa, h1, h2⟩
      rcases Crossing.eq_or_eq_endFlip (φ := χ) (ω := ω) (hω.trans hχ.symm) hχa.symm
        (by rw [hχ, hχa]; exact h1) (by rw [hχ, hχa]; exact h2) with e | e
      · exact e ▸ hC
      · exact e ▸ Setoid.trans' _ hC (circleSetoid_apply_left Q.endPerm Q.sidePerm χ)
    · exact fun h => ⟨ω, h, hω, rfl,
        hω ▸ Q.rel_refl (ω.tetrahedron, ω.face) _ ω.onFace_near ω.near_mem,
        hω ▸ Q.dual.rel_refl (ω.tetrahedron, ω.face) _ ω.onFace_far ω.far_notMem⟩
  have hinv : ∀ {a} {x x' y : RimPoint N a}, Q.rimSetoid φ.tetrahedron a x x' →
      (hits a x y ∨ hits a y x → hits a x' y ∨ hits a y x') := by
    rintro a x x' y h (⟨χ, hC, h1, h2, h3, h4⟩ | ⟨χ, hC, h1, h2, h3, h4⟩) <;> rcases h with h | h
    · exact Or.inl ⟨χ, hC, h1, h2, Q.rel_trans _ _ _ _ h3 h, h4⟩
    · exact absurd (Q.rel_mem' h3).2.2.2 (Q.dual.rel_mem _ _ _ h).2
    · exact absurd (Q.rel_mem _ _ _ h).2 h4.2.2.2.1
    · exact Or.inr ⟨χ, hC, h1, h2, h3, Q.dual.rel_trans _ _ _ _ h4 h⟩
  obtain ⟨s, hs, hj⟩ := (Q.faceRegions φ.tetrahedron).exists_potential_of_jumps
    (fun a x y => if hits a x y ∨ hits a y x then 1 else 0)
    (fun a x y => if_congr Or.comm rfl rfl)
    (fun a {x x' y} h => if_congr ⟨hinv h, hinv (Setoid.symm' _ h)⟩ rfl rfl)
    (by
      intro a b x y x' y' hx hy hA hB hne
      refine if_congr ?_ rfl rfl
      have hx : x.1 = x'.1 := hx
      have hy : y.1 = y'.1 := hy
      have hA : x.1.Adj y.1 := hA
      have hB : x'.1.Adj y'.1 := hB
      have key : ∀ (u v : RimPoint N a) (u' v' : RimPoint N b), u.1 = u'.1 → v.1 = v'.1 →
          u.1.Adj v.1 → (hits a u v ↔ hits b u' v') := by
        intro u v u' v' hu hv hadj
        by_cases hm : u.1 ∈ Q.pts φ.tetrahedron ∧ v.1 ∉ Q.pts φ.tetrahedron
        · let ω : Q.Crossing := ⟨_, a, u.1, v.1, u.2, v.2, hadj, hm.1, hm.2⟩
          let ω' : Q.Crossing := ⟨_, b, u.1, v.1, hu ▸ u'.2, hv ▸ v'.2, hadj, hm.1, hm.2⟩
          have e' : (⟨ω'.near, ω'.onFace_near⟩ : RimPoint N b) = u' := Subtype.ext hu
          have e'' : (⟨ω'.far, ω'.onFace_far⟩ : RimPoint N b) = v' := Subtype.ext hv
          have h1 := hiff ω rfl
          have h2 := hiff ω' rfl
          rw [e', e''] at h2
          refine h1.trans (Iff.trans ?_ h2.symm)
          rcases eq_or_ne a b with rfl | hab
          · exact Iff.rfl
          · have : ω' = ω.sideFlip := Crossing.eq_sideFlip rfl rfl rfl hab.symm
            rw [this]
            exact ⟨fun h => Setoid.trans' _ h (circleSetoid_apply_right Q.endPerm Q.sidePerm ω),
              fun h => Setoid.trans' _ h
                (Setoid.symm' _ (circleSetoid_apply_right Q.endPerm Q.sidePerm ω))⟩
        · constructor
          · rintro ⟨χ, -, -, -, h3, h4⟩
            exact absurd ⟨(Q.rel_mem' h3).2.2.2, h4.2.2.2.1⟩ hm
          · rintro ⟨χ, -, -, -, h3, h4⟩
            exact absurd ⟨hu ▸ (Q.rel_mem' h3).2.2.2, hv ▸ h4.2.2.2.1⟩ hm
      exact or_congr (key x y x' y' hx hy hA) (key y x y' x' hy hx hA.symm))
  -- the jump at both crossings
  have hjump : ∀ ω : Q.Crossing, ω.tetrahedron = φ.tetrahedron →
      (s ω.near + s ω.far = 1 ↔ C ω) := by
    intro ω hω
    have hne : ¬ (Q.faceRegions φ.tetrahedron).regions ω.face ⟨ω.near, ω.onFace_near⟩
        ⟨ω.far, ω.onFace_far⟩ := by
      rintro (h | h)
      · exact ω.far_notMem (hω ▸ (Q.rel_mem' h).2.2.2)
      · exact (Q.dual.rel_mem _ _ _ h).2 (hω ▸ ω.near_mem)
    have h := hj ω.face ⟨ω.near, ω.onFace_near⟩ ⟨ω.far, ω.onFace_far⟩ ω.adj hne
    have hno : ¬ hits ω.face ⟨ω.far, ω.onFace_far⟩ ⟨ω.near, ω.onFace_near⟩ := by
      rintro ⟨χ, -, -, -, h3, -⟩
      exact ω.far_notMem (hω ▸ (Q.rel_mem' h3).2.2.2)
    change s ω.near + s ω.far = _ at h
    rw [h, ← hiff ω hω]
    split_ifs with hh
    · exact ⟨fun _ => hh.resolve_right hno, fun _ => rfl⟩
    · exact ⟨fun e => absurd e zero_ne_one, fun e => absurd (Or.inl e) hh⟩
  let ψ : Q.Crossing := ⟨_, ha₀, p₀, r₀, hp₀, hr₀, hadj₀, hY₀, hX₀⟩
  refine (hjump ψ rfl).1 ?_
  change s p₀ + s r₀ = 1
  rw [← hs _ _ (Q.component_iff.2 (Or.inl hnear)), ← hs _ _ (Q.component_iff.2 (Or.inr hfar))]
  exact (hjump φ rfl).2 (Setoid.refl' _ φ)

end NormalSurfaces.State
