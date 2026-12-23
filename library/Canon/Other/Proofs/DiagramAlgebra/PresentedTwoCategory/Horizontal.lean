import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# Horizontal composition in a presented linear 2-category

Whiskering respects degrees and relations, and two diagrams placed side by side slide past each
other by the interchange relation. Hence juxtaposition descends to 2-arrows and is functorial.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

open MonoidAlgebra GradedTwoQuiver

lemma whisker_mem_relations {lam mu : X} {x y : List L} (u v : List L)
    (hv : lam + S.quiver.pathWeight v = mu) {a : S.quiver.DiagramAlgebra k}
        (ha : a ∈ S.relations mu x y) :
    S.quiver.whisker k u v a ∈ S.relations lam (u ++ x ++ v) (u ++ y ++ v) := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u', v', s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    refine Submodule.subset_span ⟨u ++ u', v' ++ v, s, t, r, S.quiver.whisker k u v p,
        S.quiver.whisker k u v q,
      ?_, ?_, ?_, by simp [whisker_whisker]⟩
    · have : lam + S.quiver.pathWeight (v' ++ v) = mu + S.quiver.pathWeight v' := by
        rw [GradedTwoQuiver.pathWeight_append, ← hv]
        abel
      rwa [this]
    · simpa using whisker_mem_diagrams u v hp
    · simpa using whisker_mem_diagrams u v hq
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

lemma interchange_slices (lam : X) (s t : S.quiver.Slice) :
    S.quiver.whisker k [] t.source (S.quiver.slice k s.left s.gen s.right) *
          S.quiver.whisker k s.target [] (S.quiver.slice k t.left t.gen t.right) -
        S.quiver.whisker k s.source [] (S.quiver.slice k t.left t.gen t.right) *
          S.quiver.whisker k [] t.target (S.quiver.slice k s.left s.gen s.right) ∈
      S.relations lam (s.source ++ t.source) (s.target ++ t.target) := by
  refine Submodule.subset_span ⟨s.left, t.right, _, _, _, 1, 1,
    LocalRelation.interchange _ s.gen t.gen (s.right ++ t.left), ?_, ?_, ?_⟩
  · convert one_mem_diagrams (k := k) (s.source ++ t.source) using 2
    simp [Slice.source]
  · convert one_mem_diagrams (k := k) (s.target ++ t.target) using 2
    simp [Slice.target]
  · simp [whisker_slice, Slice.source, Slice.target]

lemma interchange_slice_list (lam : X) (s : S.quiver.Slice) {y y' : List L}
    {q : List (S.quiver.Slice)}
    (hq : GradedTwoQuiver.IsDiagram y q y') :
    S.quiver.whisker k [] y (S.quiver.slice k s.left s.gen s.right) *
          S.quiver.whisker k s.target [] (single (FreeMonoid.ofList q) 1) -
        S.quiver.whisker k s.source [] (single (FreeMonoid.ofList q) 1) *
          S.quiver.whisker k [] y' (S.quiver.slice k s.left s.gen s.right) ∈
      S.relations lam (s.source ++ y) (s.target ++ y') := by
  induction q generalizing y with
  | nil =>
    cases hq
    simp [← MonoidAlgebra.one_def]
  | cons t q ih =>
    obtain ⟨rfl, hq⟩ := hq
    simp only [single_cons, map_mul]
    have hs := slice_mem_diagrams (k := k) s.left s.gen s.right
    have h₁ := mul_mem_relations_right (interchange_slices (S := S) lam s t)
      (show S.quiver.whisker k s.target [] (single (FreeMonoid.ofList q) 1) ∈
          S.quiver.diagrams k (s.target ++ t.target) (s.target ++ y') by
        simpa using whisker_mem_diagrams s.target [] (single_mem_diagrams (k := k) hq))
    have h₂ := mul_mem_relations_left
      (show S.quiver.whisker k s.source [] (S.quiver.slice k t.left t.gen t.right) ∈
          S.quiver.diagrams k (s.source ++ t.source) (s.source ++ t.target) by
        simpa [Slice.source, Slice.target] using
          whisker_mem_diagrams s.source [] (slice_mem_diagrams (k := k) t.left t.gen t.right))
      (ih hq)
    convert add_mem h₁ h₂ using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

lemma interchange_lists (lam : X) {x x' y y' : List L} {p q : List (S.quiver.Slice)}
    (hp : GradedTwoQuiver.IsDiagram x p x') (hq : GradedTwoQuiver.IsDiagram y q y') :
    S.quiver.whisker k [] y (single (FreeMonoid.ofList p) 1) *
          S.quiver.whisker k x' [] (single (FreeMonoid.ofList q) 1) -
        S.quiver.whisker k x [] (single (FreeMonoid.ofList q) 1) *
          S.quiver.whisker k [] y' (single (FreeMonoid.ofList p) 1) ∈
      S.relations lam (x ++ y) (x' ++ y') := by
  induction p generalizing x with
  | nil =>
    cases hp
    simp [← MonoidAlgebra.one_def]
  | cons s p ih =>
    obtain ⟨rfl, hp⟩ := hp
    simp only [single_cons, map_mul]
    have hs : ∀ w : List L, S.quiver.whisker k [] w (S.quiver.slice k s.left s.gen s.right) ∈
        S.quiver.diagrams k (s.source ++ w) (s.target ++ w) := fun w => by
      simpa [Slice.source, Slice.target] using
        whisker_mem_diagrams [] w (slice_mem_diagrams (k := k) s.left s.gen s.right)
    have h₁ := mul_mem_relations_left (hs y) (ih hp)
    have h₂ := mul_mem_relations_right (interchange_slice_list (S := S) lam s hq)
      (show S.quiver.whisker k [] y' (single (FreeMonoid.ofList p) 1) ∈
          S.quiver.diagrams k (s.target ++ y') (x' ++ y') by
        simpa using whisker_mem_diagrams [] y' (single_mem_diagrams (k := k) hp))
    convert add_mem h₁ h₂ using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

/-- Diagrams placed side by side may be slid vertically past each other modulo the relations. -/
lemma interchange (lam : X) {x x' y y' : List L} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x x') (hb : b ∈ S.quiver.diagrams k y y') :
    S.quiver.whisker k [] y a * S.quiver.whisker k x' [] b - S.quiver.whisker k x [] b *
        S.quiver.whisker k [] y' a ∈
      S.relations lam (x ++ y) (x' ++ y') := by
  rw [diagrams, supported_eq_span_single] at ha hb
  induction ha using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' =>
    convert add_mem h h' using 1
    simp only [map_add, add_mul, mul_add]
    abel
  | smul c e _ h =>
    convert Submodule.smul_mem _ c h using 1
    simp [smul_sub]
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    induction hb using Submodule.span_induction with
    | zero => simp
    | add e e' _ _ h h' =>
      convert add_mem h h' using 1
      simp only [map_add, add_mul, mul_add]
      abel
    | smul c e _ h =>
      convert Submodule.smul_mem _ c h using 1
      simp [smul_sub]
    | mem e he =>
      obtain ⟨q, hq, rfl⟩ := he
      simpa using interchange_lists (k := k) (S := S) lam hp hq

lemma horizontal_mem {lam mu : X} {F F' G G' : List L} {m n p : Γ}
    (hG : lam + S.quiver.pathWeight G = mu) (h : m + n = p) {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k mu F F' m)
        (hb : b ∈ S.quiver.homogeneousDiagrams k lam G G' n) :
    S.quiver.whisker k [] G a * S.quiver.whisker k F' [] b ∈
      S.quiver.homogeneousDiagrams k lam (F ++ G) (F' ++ G') p := by
  refine mul_mem_homogeneousDiagrams ?_ ?_ h (y := F' ++ G)
  · simpa using whisker_mem_homogeneousDiagrams [] G hG ha
  · simpa using whisker_mem_homogeneousDiagrams F' [] (by simp) hb

/-- Horizontal composition on representatives, with values in classes. -/
def horizontalAux {lam mu : X} {F F' G G' : List L}
    {m n p : Γ} (hG : lam + S.quiver.pathWeight G = mu) (h : m + n = p) :
    S.quiver.homogeneousDiagrams k mu F F' m →ₗ[k] S.quiver.homogeneousDiagrams k lam G G' n →ₗ[k]
      S.TwoHom lam (F ++ G) (F' ++ G') p :=
  LinearMap.mk₂ k (fun a b => Submodule.Quotient.mk
      ⟨S.quiver.whisker k [] G a * S.quiver.whisker k F' [] b, horizontal_mem hG h a.2 b.2⟩)
    (fun a a' b => by rw [← Submodule.Quotient.mk_add]; simp [add_mul])
    (fun c a b => by rw [← Submodule.Quotient.mk_smul]; simp)
    (fun a b b' => by rw [← Submodule.Quotient.mk_add]; simp [mul_add])
    (fun c a b => by rw [← Submodule.Quotient.mk_smul]; simp)

/-- Horizontal composition of 2-arrows: the first diagram is placed to the left of the second.
The left diagram is applied first; by the interchange relation the other order gives the same
class.


-/
def horizontal {lam mu : X} {F F' G G' : List L} {m n p : Γ}
    (hG : lam + S.quiver.pathWeight G = mu) (h : m + n = p) :
    S.TwoHom mu F F' m →ₗ[k] S.TwoHom lam G G' n →ₗ[k]
      S.TwoHom lam (F ++ G) (F' ++ G') p :=
  LinearMap.liftQ₂ _ _ (horizontalAux hG h)
    (fun a ha => by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun b => (Submodule.Quotient.mk_eq_zero _).2 ?_)
      refine mul_mem_relations_right (y := F' ++ G) ?_ ?_
      · simpa using whisker_mem_relations [] G hG ha
      · simpa using whisker_mem_diagrams F' [] (homogeneousDiagrams_le _ _ _ _ b.2))
    (fun b hb => by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero _).2 ?_)
      refine mul_mem_relations_left (y := F' ++ G) ?_ ?_
      · simpa using whisker_mem_diagrams [] G (homogeneousDiagrams_le _ _ _ _ a.2)
      · simpa using whisker_mem_relations F' [] (by simp) hb)

@[simp] lemma horizontal_mk {lam mu : X} {F F' G G' : List L} {m n p : Γ}
    (hG : lam + S.quiver.pathWeight G = mu) (h : m + n = p)
    (a : S.quiver.homogeneousDiagrams k mu F F' m) (b : S.quiver.homogeneousDiagrams k lam G G' n) :
    horizontal (S := S) hG h (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk
        ⟨S.quiver.whisker k [] G a.1 * S.quiver.whisker k F' [] b.1, horizontal_mem hG h a.2 b.2⟩ :=
  rfl

namespace ShiftedPath

variable {lam mu nu : X}

/-- Horizontal composition of 2-arrows between composable 1-arrows: the diagrams are placed
side by side, the first factor on the left. -/
def hcompHom {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu} (f : F ⟶ F')
    (g : G ⟶ G') : F.hcomp G ⟶ F'.hcomp G' :=
  horizontal G.weight_eq (by simp [hcomp]; abel) f g

@[simp] lemma hcompHom_id (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) :
    hcompHom (𝟙 F) (𝟙 G) = 𝟙 (F.hcomp G) := by
  refine (Submodule.Quotient.eq _).2 ?_
  show _ - _ ∈ S.relations lam (F.path ++ G.path) (F.path ++ G.path)
  simp

lemma hcompHom_comp {F F' F'' : S.ShiftedPath mu nu} {G G' G'' : S.ShiftedPath lam mu}
    (f : F ⟶ F') (f' : F' ⟶ F'') (g : G ⟶ G') (g' : G' ⟶ G'') :
    hcompHom (f ≫ f') (g ≫ g') = hcompHom f g ≫ hcompHom f' g' := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
  induction f' using Submodule.Quotient.induction_on with
  | H a' =>
  induction g using Submodule.Quotient.induction_on with
  | H b =>
  induction g' using Submodule.Quotient.induction_on with
  | H b' =>
    refine (Submodule.Quotient.eq _).2 ?_
    show _ - _ ∈ S.relations lam (F.path ++ G.path) (F''.path ++ G''.path)
    have ha' := homogeneousDiagrams_le _ _ _ _ a'.2
    have hb := homogeneousDiagrams_le _ _ _ _ b.2
    have h := mul_mem_relations_right
      (mul_mem_relations_left
        (show S.quiver.whisker k [] G.path a.1 ∈ S.quiver.diagrams k (F.path ++ G.path)
            (F'.path ++ G.path) by
          simpa using whisker_mem_diagrams [] G.path (homogeneousDiagrams_le _ _ _ _ a.2))
        (interchange (S := S) lam ha' hb))
      (show S.quiver.whisker k F''.path [] b'.1 ∈ S.quiver.diagrams k (F''.path ++ G'.path)
          (F''.path ++ G''.path) by
        simpa using whisker_mem_diagrams F''.path [] (homogeneousDiagrams_le _ _ _ _ b'.2))
    convert h using 1
    simp only [map_mul, mul_sub, sub_mul, mul_assoc]

end ShiftedPath

end TwoPresentation

end Canon
