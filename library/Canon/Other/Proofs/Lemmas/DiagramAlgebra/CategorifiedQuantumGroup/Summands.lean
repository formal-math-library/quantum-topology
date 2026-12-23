import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Square

/-!
# Decompositions of summands of sequences

A summand of a sequence cut out by an idempotent combination of diagrams has as class the sum of
the classes of summands through which the idempotent factors orthogonally.

## Main statements

* `Canon.CategorifiedQuantumGroup.of_summand_eq_sum`
* `Canon.CategorifiedQuantumGroup.of_summand_eq_of_eq`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X}
  {w w' : SignedSequence I}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

lemma ofPath_eq_summand_one (h : lam + R.seqWeight w = mu) :
    K0.ofPath (S := presentation R P) w h =
      K0.of (summand (R := R) (P := P) h 0 1 (one_mem_homogeneousDiagrams (Q := quiver R) lam w)
        (Congr.of_eq (mul_one 1))) := by
  let M : (presentation R P).ShiftedPath lam mu := ⟨w, h, 0⟩
  let G := summand (R := R) (P := P) h 0 1 (one_mem_homogeneousDiagrams (Q := quiver R) lam w)
    (Congr.of_eq (mul_one 1))
  have h1 : G.p = 𝟙 ((Mat_.embedding _).obj M) := (Mat_.embedding _).map_id M
  refine SplitK0.of_eq_of_iso
    { hom := ⟨G.p, show 𝟙 _ ≫ G.p ≫ G.p = G.p by rw [Category.id_comp]; exact G.idem⟩
      inv := ⟨G.p, show G.p ≫ G.p ≫ 𝟙 _ = G.p by rw [Category.comp_id]; exact G.idem⟩
      hom_inv_id := Karoubi.hom_ext _ _ (G.idem.trans h1)
      inv_hom_id := Karoubi.hom_ext _ _ G.idem }

/-- A map between shifted sequences in the completion. -/
def embeddedHom (M N : (presentation R P).ShiftedPath lam mu) (a : (quiver R).DiagramAlgebra k)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift)) :
    (Mat_.embedding _).obj M ⟶ (Mat_.embedding _).obj N :=
  (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) a ha)

lemma sum_embeddedHom {ι : Type*} (s : Finset ι) (M N : (presentation R P).ShiftedPath lam mu)
    (a : ι → (quiver R).DiagramAlgebra k)
    (ha : ∀ r, a r ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift)) :
    ∑ r ∈ s, embeddedHom M N (a r) (ha r) =
      embeddedHom M N (∑ r ∈ s, a r) (sum_mem fun r _ => ha r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, embeddedHom]
    refine ((Mat_.embedding _).map_zero M N).symm.trans (congrArg _ ?_)
    exact (map_zero (Submodule.mkQ _)).symm
  | insert r q hr ih =>
    simp only [Finset.sum_insert hr, embeddedHom] at ih ⊢
    rw [ih]
    refine ((Mat_.embedding _).map_add).symm.trans (congrArg _ ?_)
    refine Eq.trans (b := ShiftedPath.homMk (S := presentation R P) (a r + ∑ x ∈ q, a x)
      (add_mem (ha r) (sum_mem fun x _ => ha x))) ?_ ?_
    · exact (map_add (Submodule.mkQ _) _ _).symm
    · exact ShiftedPath.homMk_eq (S := presentation R P) _ _ (Congr.refl _)

/-- The map between two summands given by a combination of diagrams that the idempotents fix. -/
def summandHom {h : lam + R.seqWeight w = mu} {h' : lam + R.seqWeight w' = mu} {t t' : ℤ}
    {a b : (quiver R).DiagramAlgebra k}
    {ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0}
    {ha' : (presentation R P).Congr lam w w (a * a) a}
    {hb : b ∈ (quiver R).homogeneousDiagrams k lam w' w' 0}
    {hb' : (presentation R P).Congr lam w' w' (b * b) b}
    (c : (quiver R).DiagramAlgebra k)
    (hc : c ∈ (quiver R).homogeneousDiagrams k lam w w' (t - t'))
    (hac : (presentation R P).Congr lam w w' (a * c) c)
    (hcb : (presentation R P).Congr lam w w' (c * b) c) :
    summand (R := R) (P := P) h t a ha ha' ⟶ summand h' t' b hb hb' where
  f := embeddedHom ⟨w, h, t⟩ ⟨w', h', t'⟩ c hc
  comm := by
    have e₁ : embeddedHom ⟨w, h, t⟩ ⟨w', h', t'⟩ c hc ≫ (summand (R := R) (P := P) h' t' b hb
        hb').p =
        embeddedHom ⟨w, h, t⟩ ⟨w', h', t'⟩ c hc := embedding_map_comp _ _ _ hcb
    have e₂ : (summand (R := R) (P := P) h t a ha ha').p ≫ embeddedHom ⟨w, h, t⟩ ⟨w', h', t'⟩ c hc =
        embeddedHom ⟨w, h, t⟩ ⟨w', h', t'⟩ c hc := embedding_map_comp _ _ _ hac
    exact (congrArg _ e₁).trans e₂

lemma summand_p {h : lam + R.seqWeight w = mu} {t : ℤ} {a : (quiver R).DiagramAlgebra k}
    {ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0}
    {ha' : (presentation R P).Congr lam w w (a * a) a} :
    (𝟙 (summand (R := R) (P := P) h t a ha ha') : summand h t a ha ha' ⟶ _).f =
      embeddedHom ⟨w, h, t⟩ ⟨w, h, t⟩ a (by simpa using ha) := rfl

lemma embeddedHom_congr {M N : (presentation R P).ShiftedPath lam mu}
    {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb' : b ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (h : (presentation R P).Congr lam M.path N.path a b) :
    embeddedHom M N a ha = embeddedHom M N b hb' :=
  congrArg _ (ShiftedPath.homMk_eq (S := presentation R P) ha hb' h)

/-- Endomorphisms of a summand given by combinations of diagrams that add up to its idempotent add
up to the identity. -/
lemma sum_eq_id_of_congr {ι : Type*} (s : Finset ι) {h : lam + R.seqWeight w = mu} {t : ℤ}
    {a : (quiver R).DiagramAlgebra k}
    {ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0}
    {ha' : (presentation R P).Congr lam w w (a * a) a}
    (u : ι → (summand (R := R) (P := P) h t a ha ha' ⟶ summand h t a ha ha'))
    (x : ι → (quiver R).DiagramAlgebra k)
    (hx : ∀ r, x r ∈ (quiver R).homogeneousDiagrams k lam w w (t - t))
    (hu : ∀ r, (u r).f = embeddedHom ⟨w, h, t⟩ ⟨w, h, t⟩ (x r) (hx r))
    (hsum : (presentation R P).Congr lam w w (∑ r ∈ s, x r) a) :
    ∑ r ∈ s, u r = 𝟙 _ := by
  refine Karoubi.hom_ext _ _ ?_
  rw [Karoubi.sum_hom, Finset.sum_congr rfl fun r _ => hu r]
  let M : (presentation R P).ShiftedPath lam mu := ⟨w, h, t⟩
  have e₁ := sum_embeddedHom (R := R) (P := P) s M M x hx
  have e₂ := embeddedHom_congr (R := R) (P := P) (M := M) (N := M) (sum_mem fun r _ => hx r)
    (show a ∈ (quiver R).homogeneousDiagrams k lam w w (t - t) by rwa [sub_self]) hsum
  exact e₁.trans (e₂.trans (summand_p (ha := ha) (ha' := ha')).symm)

/-- An idempotent that is an orthogonal sum of products through other idempotents splits its
summand. -/
theorem of_summand_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (h : lam + R.seqWeight w = mu) (t : ℤ) {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (ha' : (presentation R P).Congr lam w w (a * a) a)
    (v : ι → SignedSequence I) (hv : ∀ r, lam + R.seqWeight (v r) = mu) (t' : ι → ℤ)
    (b c d : ι → (quiver R).DiagramAlgebra k)
    (hb : ∀ r, b r ∈ (quiver R).homogeneousDiagrams k lam (v r) (v r) 0)
    (hb' : ∀ r, (presentation R P).Congr lam (v r) (v r) (b r * b r) (b r))
    (hc : ∀ r, c r ∈ (quiver R).homogeneousDiagrams k lam w (v r) (t - t' r))
    (hd : ∀ r, d r ∈ (quiver R).homogeneousDiagrams k lam (v r) w (t' r - t))
    (hac : ∀ r, (presentation R P).Congr lam w (v r) (a * c r) (c r))
    (hcb : ∀ r, (presentation R P).Congr lam w (v r) (c r * b r) (c r))
    (hbd : ∀ r, (presentation R P).Congr lam (v r) w (b r * d r) (d r))
    (hda : ∀ r, (presentation R P).Congr lam (v r) w (d r * a) (d r))
    (hsum : (presentation R P).Congr lam w w (∑ r ∈ s, c r * d r) a)
    (hself : ∀ r ∈ s, (presentation R P).Congr lam (v r) (v r) (d r * c r) (b r))
    (hne : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' →
      (presentation R P).Congr lam (v r) (v r') (d r * c r') 0) :
    K0.of (summand (R := R) (P := P) h t a ha ha') =
      ∑ r ∈ s, K0.of (summand (hv r) (t' r) (b r) (hb r) (hb' r)) := by
  let M : (presentation R P).ShiftedPath lam mu := ⟨w, h, t⟩
  let N : ι → (presentation R P).ShiftedPath lam mu := fun r => ⟨v r, hv r, t' r⟩
  let F := summand (R := R) (P := P) h t a ha ha'
  let G : ι → (presentation R P).Completion lam mu := fun r =>
    summand (hv r) (t' r) (b r) (hb r) (hb' r)
  let U : ∀ r, F ⟶ G r := fun r => summandHom (c r) (hc r) (hac r) (hcb r)
  let U' : ∀ r, G r ⟶ F := fun r => summandHom (d r) (hd r) (hbd r) (hda r)
  refine SplitK0.of_eq_sum s U U' (Karoubi.hom_ext _ _ ?_) (fun r hr => Karoubi.hom_ext _ _ ?_)
    fun r hr r' hr' hne' => Karoubi.hom_ext _ _ ?_
  · rw [sum_eq_id_of_congr s (fun r => U r ≫ U' r) (fun r => c r * d r)
      (fun r => mul_mem_homogeneousDiagrams (hc r) (hd r) (by abel))
      (fun r => embedding_map_comp _ _ _ (Congr.refl _)) hsum]
  · exact embedding_map_comp _ _ _ (hself r hr)
  · exact embedding_map_comp_eq_zero _ _ (hne r hr r' hr' hne')

/-- Congruent idempotents cut out summands of one class. -/
lemma of_summand_eq_of_eq (h : lam + R.seqWeight w = mu) (t : ℤ)
    {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (ha' : (presentation R P).Congr lam w w (a * a) a)
    (hb' : (presentation R P).Congr lam w w (b * b) b)
    (hab : (presentation R P).Congr lam w w a b) :
    K0.of (summand (R := R) (P := P) h t a ha ha') = K0.of (summand h t b hb hb') :=
  of_summand_eq h t t a b a a ha hb ha' hb' (by simpa using ha) (by simpa using ha)
    ha' ((hab.symm.mul_left (homogeneousDiagrams_le _ _ _ _ ha)).trans ha')
    ((hab.symm.mul_right (homogeneousDiagrams_le _ _ _ _ ha)).trans ha') ha'
    ha' (ha'.trans hab)

end CategorifiedQuantumGroup

end Canon
