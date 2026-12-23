import Canon.Other.Proofs.Lemmas.Braid.Labelled.Markov
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# Labelled closures of one braid are isotopic

Markov moves that carry labels along are followed by isotopies of closed links that keep the
components through the positions. With Markov's theorem for labelled closures this shows that a
labelled closure of a braid is carried onto the closed link of any word of the braid by an isotopy
that takes the component labelled by a position to the component through it.

## Main results

* `Canon.BraidGroup.exists_isIsotopicMatching_of_labelEquiv`
* `Canon.BraidGroup.IsLabelledClosure.isIsotopicMatching_closedLink`
* `Canon.BraidGroup.IsLabelledClosure.isIsotopicMatching`
-/

noncomputable section

open Function

namespace Canon.BraidGroup

open BraidWord TracedBraid

variable {κ : Type*}

/-- A letter of a braid on a strand more after a widened braid is a stabilisation. -/
private lemma widen_mul_letter {n : ℕ} (hn : 0 < n) (α : BraidGroup n) (o : Bool) :
    widen α * letter (n + 1) (n - 1) o = stabilization hn α o := by
  rw [letter, gen_of_lt (show n - 1 + 1 < n + 1 by omega), stabilization]
  rfl

/-- The closed links of `v` and `w` are isotopic by a map that turns the labels of `x` at the
positions into those of `y`. -/
private def Follows (x y : Labelled κ) : Prop :=
  ∀ (v : BraidWord x.1.1) (w : BraidWord y.1.1), ofWord v = x.1.2 → ofWord w = y.1.2 →
    ∀ F : Fin v.closedLink.numComponents → κ, (∀ p : Fin x.1.1, x.2 p = F (v.componentAt p)) →
      ∃ g G, v.closedLink.IsIsotopicMatching w.closedLink id g ∧ F = G ∘ g ∧
        ∀ q : Fin y.1.1, y.2 q = G (w.componentAt q)

/-- Isotopies that match positions give isotopies that follow labels matched alike. -/
private lemma follows_of_matching {x y : Labelled κ}
    (h : ∀ (v : BraidWord x.1.1) (w : BraidWord y.1.1), ofWord v = x.1.2 → ofWord w = y.1.2 →
      ∃ r : Fin y.1.1 → Fin x.1.1,
        v.closedLink.IsIsotopicMatching w.closedLink (v.componentAt ∘ r) w.componentAt ∧
          ∀ q : Fin y.1.1, y.2 q = x.2 (r q)) : Follows x y := by
  intro v w hv hw F hF
  obtain ⟨r, ⟨e, ψ, c, hc, he⟩, hr⟩ := h v w hv hw
  refine ⟨e, F ∘ e.symm, ⟨e, ψ, c, hc, fun _ => rfl⟩, by simp [comp_assoc], fun q => ?_⟩
  rw [hr, hF, comp_apply, ← he q, Equiv.symm_apply_apply]
  rfl

/-- A change of labelled braids is followed both ways. -/
private lemma follows_of_labelStep {x y : Labelled κ} (h : LabelStep 0 x y)
    (hx : IsConsistent 0 x) : Follows x y ∧ Follows y x := by
  cases h with
  | @conj n l _ β f =>
    have hl : ∀ q : Fin n, strandPerm n (gen n l) q = toPerm (gen n l) q := fun q =>
      strandPerm_apply _ q.isLt
    refine ⟨follows_of_matching fun v w hv hw => ⟨toPerm (gen n l),
        isIsotopicMatching_closedLink_conj _ (by rw [hw, hv]), fun q => congrArg f (hl q)⟩,
      follows_of_matching fun v w hv hw => ⟨(toPerm (gen n l)).symm,
        ((isIsotopicMatching_closedLink_conj (w := w) (w' := v) (gen n l)
            (by rw [hv, hw])).symm.comp (toPerm (gen n l)).symm).trans ?_, fun q => ?_⟩⟩
    · rw [comp_assoc, Equiv.self_comp_symm, comp_id]
      exact Link.isIsotopicMatching_refl _ _
    · exact congrArg f
          ((hl _).trans (congrArg Fin.val ((toPerm (gen n l)).apply_symm_apply q))).symm
  | @stab n _ hn α β o f =>
    set γ := widen α * letter (n + 1) (n - 1) o * widen β with hγ
    let last : Fin n := ⟨n - 1, by omega⟩
    -- the isotopy of the stabilisation between the two words
    have key : ∀ (v : BraidWord n) (w : BraidWord (n + 1)), ofWord v = α * β → ofWord w = γ →
        w.closedLink.IsIsotopicMatching v.closedLink (w.componentAt ∘ Fin.castSucc)
          v.componentAt := by
      intro v w hv hw
      obtain ⟨a, ha⟩ := ofWord_surjective (β * α)
      obtain ⟨s, hs⟩ := ofWord_surjective (stabilization hn (ofWord a) o)
      have h₁ : v.closedLink.IsIsotopicMatching a.closedLink (v.componentAt ∘ toPerm α)
          a.componentAt := isIsotopicMatching_closedLink_conj α (by rw [ha, hv]; group)
      have h₂ := isIsotopicMatching_closedLink_stabilization a hn o s hs
      have h₃ : s.closedLink.IsIsotopicMatching w.closedLink
          (s.componentAt ∘ toPerm (widen β)) w.componentAt :=
        isIsotopicMatching_closedLink_conj (widen β) (by
          rw [hs, hw, hγ, ← widen_mul_letter, ha, map_mul]; group)
      have hβ : ∀ p : Fin n, toPerm (widen β) p.castSucc = (toPerm β p).castSucc := fun p =>
        Fin.ext <| (strandPerm_apply (widen β) p.castSucc.isLt).symm.trans <| by
          rw [strandPerm_widen]; exact strandPerm_apply β p.isLt
      have h₄ : w.closedLink.IsIsotopicMatching s.closedLink (w.componentAt ∘ Fin.castSucc)
          (s.componentAt ∘ Fin.castSucc ∘ toPerm β) := by
        convert (h₃.comp Fin.castSucc).symm using 1
        funext p
        simp [hβ]
      have h₅ : v.componentAt = v.componentAt ∘ toPerm α ∘ toPerm β := funext fun p => by
        show v.componentAt p = v.componentAt (toPerm α (toPerm β p))
        rw [← Equiv.Perm.mul_apply, ← map_mul, ← hv, v.componentAt_toPerm]
      rw [h₅]
      exact (h₄.trans (h₂.comp (toPerm β))).trans (h₁.symm.comp (toPerm β))
    refine ⟨follows_of_matching fun v w hv hw =>
        ⟨Fin.lastCases (toPerm α last) id, ?_, fun q => ?_⟩,
      follows_of_matching fun w v hw hv => ⟨Fin.castSucc, key v w hv hw, fun p => ?_⟩⟩
    · obtain ⟨e, ψ, c, hc, he⟩ := (key v w hv hw).symm
      refine ⟨e, ψ, c, hc, fun q => ?_⟩
      induction q using Fin.lastCases with
      | cast p => simpa using he p
      | last =>
        rw [comp_apply, Fin.lastCases_last, he, comp_apply, ← w.componentAt_toPerm (Fin.last n)]
        refine congrArg w.componentAt (Fin.ext ?_)
        rw [hw, ← strandPerm_apply γ (Fin.last n).isLt, Fin.val_last, hγ, strandPerm_stab hn,
          strandPerm_apply_of_le β le_rfl, Equiv.swap_apply_right,
          strandPerm_apply α last.isLt]
        rfl
    · induction q using Fin.lastCases with
      | cast p =>
        simp only [Fin.lastCases_castSucc, id]
        exact update_of_ne (ne_of_lt p.isLt) _ _
      | last =>
        simp only [Fin.lastCases_last]
        exact (update_self (f := f) n _).trans
          (congrArg f (strandPerm_apply α last.isLt))
    · exact (update_of_ne (ne_of_lt p.isLt) _ _).symm
  | @relabel n β f g hfg =>
    have key : ∀ v w : BraidWord n, ofWord v = β → ofWord w = β →
        v.closedLink.IsIsotopicMatching w.closedLink (v.componentAt ∘ id) w.componentAt :=
      fun v w hv hw => isIsotopicMatching_closedLink_of_ofWord_eq (hv.trans hw.symm)
    exact ⟨follows_of_matching fun v w hv hw => ⟨id, key v w hv hw, fun q => (hfg q q.isLt).symm⟩,
      follows_of_matching fun v w hv hw => ⟨id, key v w hv hw, fun q => hfg q q.isLt⟩⟩

/-- Equivalence of labelled braids is followed both ways. -/
private lemma follows_of_labelEquiv {x y : Labelled κ} (h : LabelEquiv 0 x y)
    (hx : IsConsistent 0 x) : Follows x y ∧ Follows y x := by
  induction h with
  | rel x y h => exact follows_of_labelStep h hx
  | refl x =>
    have : Follows x x := follows_of_matching fun v w hv hw =>
      ⟨id, isIsotopicMatching_closedLink_of_ofWord_eq (hv.trans hw.symm), fun _ => rfl⟩
    exact ⟨this, this⟩
  | symm x y h ih => exact (ih ((LabelEquiv.isConsistent_iff h).2 hx)).symm
  | trans x y z h h' ih ih' =>
    have hy := (LabelEquiv.isConsistent_iff h).1 hx
    have comp : ∀ {a b c : Labelled κ}, Follows a b → Follows b c → Follows a c := by
      intro a b c hab hbc v w hv hw F hF
      obtain ⟨u, hu⟩ := ofWord_surjective b.1.2
      obtain ⟨g, G, hg, rfl, hG⟩ := hab v u hv hu F hF
      obtain ⟨g', G', hg', rfl, hG'⟩ := hbc u w hu hw G hG
      exact ⟨g' ∘ g, G', hg.trans (hg'.comp g), rfl, hG'⟩
    exact ⟨comp (ih hx).1 (ih' hy).1, comp (ih' hy).2 (ih hx).2⟩

/-- **Labelled Markov moves are followed by isotopies.** If two braids with labellings of
their components are equivalent by labelled Markov moves, an isotopy carries the closed link
of one onto that of the other, the component through each position onto one with the same
label. -/
theorem exists_isIsotopicMatching_of_labelEquiv {n m : ℕ} {v : BraidWord n} {w : BraidWord m}
    {F : Fin v.closedLink.numComponents → κ} {G : Fin w.closedLink.numComponents → κ} {f g : ℕ → κ}
        (hf : ∀ p : Fin n, f p = F (v.componentAt p))
    (hg : ∀ q : Fin m, g q = G (w.componentAt q))
    (h : LabelEquiv 0 ((⟨n, ofWord v⟩ : Σ k, BraidGroup k), f) (⟨m, ofWord w⟩, g)) :
    ∃ e, v.closedLink.IsIsotopicMatching w.closedLink id e ∧ F = G ∘ e := by
  have hx : IsConsistent 0 ((⟨n, ofWord v⟩ : Σ k, BraidGroup k), f) := fun q _ hq => by
    show f (strandPerm n (ofWord v) q) = f q
    rw [strandPerm_apply _ hq, hf, v.componentAt_toPerm, ← hf]
  obtain ⟨e, G', he, rfl, hG'⟩ := (follows_of_labelEquiv h hx).1 v w rfl rfl F hf
  refine ⟨e, he, ?_⟩
  rw [show G' = G from funext fun i => ?_]
  obtain ⟨q, rfl⟩ := w.componentAt_surjective i
  exact (hG' q).symm.trans (hg q)

namespace IsLabelledClosure

variable {n : ℕ} {β : BraidGroup n} {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}

/-- A labelled closure is carried onto the closed link of any word of the braid by an isotopy
that takes the component labelled by a position to the component through it. -/
theorem isIsotopicMatching_closedLink (h : β.IsLabelledClosure F f) {v : BraidWord n}
    (hv : ofWord v = β) : F.toLink.IsIsotopicMatching v.closedLink f v.componentAt := by
  subst hv
  obtain ⟨hg, hC⟩ := v.exists_isLabelledClosure_closedLink
  obtain ⟨w, hw, L, hgL, strand, e₁, hs, -, hiso⟩ := id h
  obtain ⟨e₀, ψ, c, hc⟩ := (IsClosure.isIsotopic_closedLink (w := v)
    ⟨w, hw, L, (SpatialFramedLink.IsIsotopic.toLink (F := L.blackboard hgL.immersed) (G := F)
      ⟨e₁, hiso⟩).symm, hgL, strand, hs⟩ :
      F.toLink.IsIsotopic v.closedLink)
  obtain ⟨φ, hφ, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply F.toLink fun i =>
    (v.closedLink.blackboard hg.immersed).framingNumber (e₀ i)
  -- the closed link's labels, read on `F`
  have hvia : SpatialFramedLink.IsIsotopicVia ⟨F.toLink, φ, hφ⟩
      (v.closedLink.blackboard hg.immersed) e₀ :=
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨F.toLink, φ, hφ⟩)
      (G := v.closedLink.blackboard hg.immersed) e₀ ψ c hc fun i => (hn i).symm
  have hF : IsLabelledClosure (ofWord v) ⟨F.toLink, φ, hφ⟩ (e₀.symm ∘ v.componentAt) := by
    obtain ⟨w', hw', L', hg', strand', e', hs', hl', he'⟩ := hC
    refine ⟨w', hw', L', hg', strand', e'.trans e₀.symm, hs', ?_, he'.trans hvia.symm⟩
    convert hl' using 1
    funext p
    exact congrArg e'.symm (e₀.apply_symm_apply _)
  rcases n.eq_zero_or_pos with rfl | hn'
  · exact ⟨e₀, ψ, c, hc, fun p => p.elim0⟩
  let f₁ : ℕ → Fin F.numComponents := fun q => f ⟨q % n, Nat.mod_lt q hn'⟩
  let g₁ : ℕ → Fin F.numComponents := fun q => e₀.symm (v.componentAt ⟨q % n, Nat.mod_lt q hn'⟩)
  have hmod : ∀ p : Fin n, (⟨(p : ℕ) % n, Nat.mod_lt _ hn'⟩ : Fin n) = p := fun p =>
    Fin.ext (Nat.mod_eq_of_lt p.isLt)
  have hle := IsLabelledClosure.labelEquiv (φ := F.framing) (φ' := φ) (hφ := F.isFraming)
    (hφ' := hφ) h hF (g := f₁) (g' := g₁) (fun p => congrArg f (hmod p))
    fun p => congrArg (fun q => e₀.symm (v.componentAt q)) (hmod p)
  have hsurj := v.componentAt_surjective
  have hFf : ∀ p, f p = f (surjInv hsurj (v.componentAt p)) := fun p =>
    (h.apply_eq_iff _ _).2 ((v.componentAt_eq_iff _ _).1 (surjInv_eq hsurj _).symm)
  obtain ⟨e, ⟨e', ψ', c', hc', he'⟩, hFG⟩ := exists_isIsotopicMatching_of_labelEquiv (v := v)
    (w := v) (F := fun i => f (surjInv hsurj i)) (G := e₀.symm)
    (fun p => (congrArg f (hmod p)).trans (hFf p))
    (fun p => congrArg (fun q => e₀.symm (v.componentAt q)) (hmod p)) hle
  refine (Link.IsIsotopicMatching.trans ⟨e₀, ψ, c, hc, fun _ => rfl⟩
    (Link.IsIsotopicMatching.symm ⟨e', ψ', c', hc', fun p => ?_⟩) :
      F.toLink.IsIsotopicMatching v.closedLink f v.componentAt)
  show e' (v.componentAt p) = e₀ (f p)
  rw [hFf p, show f (surjInv hsurj (v.componentAt p)) = e₀.symm (e (v.componentAt p)) from
    congrFun hFG _, Equiv.apply_symm_apply, ← he']
  rfl

/-- Labelled closures of one braid are isotopic, label by label. -/
theorem isIsotopicMatching (h : β.IsLabelledClosure F f) {G : SpatialFramedLink}
    {g : Fin n → Fin G.numComponents} (h' : β.IsLabelledClosure G g) :
    F.toLink.IsIsotopicMatching G.toLink f g :=
  let ⟨_, hv⟩ := ofWord_surjective β
  (h.isIsotopicMatching_closedLink hv).trans (h'.isIsotopicMatching_closedLink hv).symm

end IsLabelledClosure

end Canon.BraidGroup

end
