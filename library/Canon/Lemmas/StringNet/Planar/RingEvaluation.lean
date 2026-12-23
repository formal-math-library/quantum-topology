/-
The evaluation on the sphere of a vertex surrounded by a ring of vertices.
-/
import Canon.Lemmas.StringNet.Planar.Evaluation
import Canon.Lemmas.StringNet.Planar.PassThread
import Canon.Lemmas.StringNet.Planar.Ring
import Canon.StringNet.FaceDuality

/-!
# The evaluation of a vertex surrounded by a ring of vertices

A graph on the sphere consists of a vertex, a ring of vertices around it and one more vertex.  Its
value is that of the last vertex paired with the first one, whose legs are passed by a strand that
goes through the ring.

## Main results

* `StringNet.Contraction.graphEvaluation_ring`: the value of the graph.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

namespace Contraction

section Faces

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}

/-- Edges in front of a contraction do not change its vertices. -/
theorem faces_behind : ∀ (l : List D) {a b : List D} (s : Contraction M base a b),
    (behind l s).faces = s.faces
  | [], _, _, _ => rfl
  | _ :: l, _, _, s => faces_behind l (s.cons _)

/-- No vertex is joined when all edges are capped. -/
theorem faces_capAll : ∀ w a : List D, (capAll w a : Contraction M base _ _).faces = []
  | [], _ => rfl
  | d :: w, a =>
    congrArg₂ (· ++ ·) (faces_behind (w.map M.flip) (cap d (w ++ a))) (faces_capAll w a)

/-- The vertex that closes all edges. -/
theorem faces_close (f : F) (d : D) (w a : List D) (h : walk M (base f) = d :: w) :
    (close f d w a h).faces = [f] :=
  congrArg₂ (· ++ ·) (faces_behind (w.map M.flip) (join f d w a h)) (faces_capAll w a)

variable {ι : Type t'} {s : ι → ι} {B R T : ι → D} {W : ι → F}
  (h : ∀ x, walk M (base (W x)) = [B x, R x, T x, M.flip (R (s x))])

/-- The vertices of a ring, joined one after the other. -/
theorem faces_crossings : ∀ (n : ℕ) (x : ι), (crossings h n x).faces = (List.iterate s x n).map W
  | 0, _ => rfl
  | n + 1, x => congrArg (W x :: ·) (faces_crossings n (s x))

/-- The vertices of the ring and the last vertex. -/
theorem faces_ring (n : ℕ) (x : ι) (f : F) (d : D) (w : List D) (hf : walk M (base f) = d :: w)
    (hT : (List.iterate s x (n + 1)).map T ++ [M.flip (R (s^[n + 1] x))] =
      ((d :: w).map M.flip).reverseAux [M.flip (R x)]) :
    (ring h n x f d w hf hT).faces = (List.iterate s x (n + 1)).map W ++ [f] := by
  have h1 : (ring h n x f d w hf hT).faces = W x :: ((crossings h n (s x)).faces ++
    (((ofEq hT : Contraction M base _ _).faces ++ (close f d w _ hf).faces) ++
      ((ofEq (by rw [M.flip_flip]) : Contraction M base [R x, M.flip (R x)]
        [M.flip (M.flip (R x)), M.flip (R x)]).faces ++ []))) := rfl
  rw [h1, faces_crossings, faces_ofEq, faces_close, faces_ofEq]
  rfl

end Faces

section Closing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (o : Orientation M) (X : E → C)

/-- The pairing of the two ends of a strand is the evaluation of their duality. -/
theorem legDuality_evaluation (d : D) : (legDuality M o X d).evaluation = legPairing o X d := by
  have key : ∀ {b b' : Bool} {Z Z' : C} (hb : b' = !b) (hZ : Z' = Z)
      (h : signed b' Z' = signed (!b) Z)
      (h' : signed b' Z' ⊗ signed b Z = signed (!b) Z ⊗ signed b Z),
      (eqToIso h).hom ▷ signed b Z ≫ (signedDuality b Z).evaluation =
        eqToHom h' ≫ signedPairing b Z := by
    rintro b _ Z _ rfl rfl h h'
    rw [eqToIso_refl, Iso.refl_hom, id_whiskerRight, eqToHom_refl]
    cases b <;> rfl
  exact key (o.2 d) (congrArg X (M.edge_flip_eq d)) _ _

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- A vertex that is closed by the vertex in the face `f` is paired with it. -/
theorem comp_closing (base : {b : F → D // ∀ f, M.face (b f) = f})
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (f : F) {w : List D}
    (hf : walk M (base.1 f) = w) (θ : 𝟙_ C ⟶ listObj (fun d => leg M o X (M.flip d)) w.reverse)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (hχ : HEq χ θ) :
    θ ≫ closing (legDuality M o X) ψ f hf = faceDuality M o k X base f χ (ψ f) • 𝟙 (𝟙_ C) := by
  subst hf
  have key : ∀ {A A' B : C} (h : A = A') (χ : 𝟙_ C ⟶ A) (θ : 𝟙_ C ⟶ A') (ψ : 𝟙_ C ⟶ B)
      (e : A' ⊗ B ⟶ 𝟙_ C), HEq χ θ → θ ≫ (ρ_ _).inv ≫ A' ◁ (ψ ≫ 𝟙 _) ≫ e =
        (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ (eqToIso h).hom ▷ B ≫ e := by
    rintro A _ B rfl χ θ ψ e h
    obtain rfl := eq_of_heq h
    rw [eqToIso_refl, Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.comp_id,
      tensorHom_def]
    monoidal
  rw [← faceDuality_spec]
  exact key (boundaryWord_mirror M o X base f) χ θ (ψ f) _ hχ

end Closing

section Map

variable {D : Type t} {ι : Type t'} {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : D → C)

/-- A word of images is the same object as the word. -/
theorem mapIso_eq (S : ι → D) : ∀ l : List ι, mapIso L S l = eqToIso (listObj_map L S l).symm
  | [] => rfl
  | x :: l => by
    have key : ∀ {A B : C} (h : A = B) (h' : L (S x) ⊗ A = L (S x) ⊗ B),
        whiskerLeftIso (L (S x)) (eqToIso h) = eqToIso h' := by
      rintro A _ rfl h'
      ext
      simp
    refine (congrArg (whiskerLeftIso (L (S x))) (mapIso_eq S l)).trans (key _ _)

end Map

section Value

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} (hM : M.HasGenus 0)
  (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) (X : E → C)
  (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)

/-- **The value of a vertex surrounded by a ring of vertices.**  The vertex `f₀` is surrounded by
the vertices `W x`, which have the sides `B x` towards `f₀`, `R x` and `R (s x)` towards each other
and `T x` towards the vertex `f₁`. -/
theorem graphEvaluation_ring {ι : Type t'} {s : ι → ι} {B R T : ι → D} {W : ι → F}
    (h : ∀ x, walk M (base.1 (W x)) = [B x, R x, T x, M.flip (R (s x))]) {n : ℕ} {x : ι}
    (hn : 0 < n) (hx : s^[n] x = x) {f₀ f₁ : F}
    (h₀ : walk M (base.1 f₀) = (List.iterate s x n).map fun x => M.flip (B x))
    (h₁ : (walk M (base.1 f₁)).reverse.map M.flip = (List.iterate s x n).map T)
    (hd : (f₀ :: ((List.iterate s x n).map W ++ [f₁])).Nodup)
    (ha : ∀ f, f ∈ f₀ :: ((List.iterate s x n).map W ++ [f₁]))
    [E' : ExactPairing (leg M o X (R x)) (leg M o X (M.flip (R x)))]
    (hE : E'.evaluation = legPairing o X (R x))
    (cl : 𝟙_ C ⟶ leg M o X (M.flip (R x)) ⊗ leg M o X (R x))
    (hcl : ∀ g : leg M o X (M.flip (R x)) ⟶ leg M o X (M.flip (R x)),
      η_ (leg M o X (R x)) (leg M o X (M.flip (R x))) ≫ leg M o X (R x) ◁ g ≫
        eqToHom (by rw [M.flip_flip]) ≫ legPairing o X (M.flip (R x)) =
          cl ≫ g ▷ leg M o X (R x) ≫ legPairing o X (R x))
    (φ : 𝟙_ C ⟶ listObj (fun x => leg M o X (M.flip (B x))) (List.iterate s x n))
    (hφ : HEq φ (ψ f₀))
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f₁)
    (hχ : HEq χ (cl ≫ _ ◁ ((λ_ _).inv ≫ φ ▷ _) ≫
      passThread (A := fun x => leg M o X (M.flip (B x))) (P := fun x => leg M o X (M.flip (R x))) s
        (pass (legPairing o X) ψ h) n x
        (eqToHom (congrArg (fun x => leg M o X (M.flip (R x))) hx) ▷ leg M o X (R x) ≫
          legPairing o X (R x)))) :
    graphEvaluation k M hM o base X ψ = faceDuality M o k X base f₁ χ (ψ f₁) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨d, w, hf⟩ : ∃ d w, walk M (base.1 f₁) = d :: w := List.exists_cons_of_ne_nil fun hf => by
    rw [hf] at h₁
    exact nomatch h₁
  have ht : (List.iterate s x (n + 1)).map T = (d :: w).reverse.map M.flip := by rw [← hf, h₁]
  have hT : (List.iterate s x (n + 1)).map T ++ [M.flip (R (s^[n + 1] x))] =
      ((d :: w).map M.flip).reverseAux [M.flip (R x)] := by
    rw [List.reverseAux_eq, ← List.map_reverse, ← ht, hx]
  let c : Contraction M base.1 (walk M (base.1 f₀)) [] := (ofEq h₀).trans (ring h n x f₁ d w hf hT)
  have hc : c.faces = (List.iterate s x (n + 1)).map W ++ [f₁] := by
    change (ofEq h₀ : Contraction M base.1 _ _).faces ++ (ring h n x f₁ d w hf hT).faces = _
    rw [faces_ofEq, faces_ring]
    rfl
  refine smul_id_injective k
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [graphEvaluation_smul_id k hM o base c (hc ▸ hd) (hc ▸ ha)]
  have h2 := comp_eval_ring (ψ := ψ) h (legDuality M o X) (legDuality_evaluation o X) n x f₁ d w hf
    hx ht hT hE cl hcl φ
  have h3 : ψ f₀ ≫ (castIso _ h₀).hom =
      φ ≫ (mapIso (leg M o X) (fun x => M.flip (B x)) (List.iterate s x (n + 1))).hom := by
    have key : ∀ {A B K : C} (h : A = K) (h' : B = K) (ψ : 𝟙_ C ⟶ A) (φ : 𝟙_ C ⟶ B), HEq φ ψ →
        ψ ≫ eqToHom h = φ ≫ eqToHom h' := by
      rintro A B K rfl rfl ψ φ h
      obtain rfl := eq_of_heq h
      rfl
    rw [mapIso_eq]
    exact key (congrArg (listObj (leg M o X)) h₀) (listObj_map _ _ _).symm _ _ hφ
  have h4 := comp_crossThread_close s (pass (legPairing o X) ψ h) (n + 1) x cl
    (eqToHom (congrArg (fun x => leg M o X (M.flip (R x))) hx) ▷ leg M o X (R x) ≫
      legPairing o X (R x)) φ
  change ψ f₀ ≫ (ofEq h₀ : Contraction M base.1 _ _).eval _ _ _ ≫
    (ring h n x f₁ d w hf hT).eval _ _ _ = _
  rw [eval_ofEq, ← Category.assoc, h3, Category.assoc, h2, h4]
  have h5 : ∀ {A₀ A₁ A₂ A₃ A₄ A₅ : C} (g₀ : A₀ ⟶ A₁) (g₁ : A₁ ⟶ A₂) (g₂ : A₂ ⟶ A₃) (g₃ : A₃ ⟶ A₄)
      (g₄ : A₄ ⟶ A₅), g₀ ≫ g₁ ≫ g₂ ≫ g₃ ≫ g₄ = (g₀ ≫ g₁ ≫ g₂ ≫ g₃) ≫ g₄ := by
    intros
    simp only [Category.assoc]
  refine (h5 _ _ _ _ _).trans (comp_closing o X k base ψ f₁ hf _ χ (hχ.trans ?_))
  have key : ∀ {A B K K' : C} (h : A = B) (h' : B = K) (h'' : K' = K) (θ : 𝟙_ C ⟶ A),
      HEq θ (θ ≫ eqToHom h ≫ eqToHom h' ≫ (eqToIso h'').inv) := by
    rintro A _ _ _ rfl rfl rfl θ
    simp
  rw [mapIso_eq, mapIso_eq]
  exact key (listObj_map _ _ _).symm (congrArg (listObj (leg M o X)) ht) (listObj_map _ _ _).symm _

end Value

end Contraction

end StringNet
