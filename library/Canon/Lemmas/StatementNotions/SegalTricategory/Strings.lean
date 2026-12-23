/-
Strings of arrows in a Segal diagram of bicategories.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.StatementNotions.Trifunctor

/-!
# Strings of arrows in a Segal diagram of bicategories

In a diagram of bicategories with the Segal condition, a string of arrows is given by its arrows, up
to equivalence. For short strings this is a biequivalence with a product of bicategories of arrows.

* `StatementNotions.SegalTricategory.arrow`: an arrow of a string.
* `StatementNotions.SegalTricategory.isBiequivalence_legs₂`,
  `StatementNotions.SegalTricategory.isBiequivalence_legs₃`,
  `StatementNotions.SegalTricategory.isBiequivalence_legs₄`: strings of two, three and four arrows.
-/

universe w v u uO w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie LabelledSimplex
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

open Trifunctor

/-- The pseudofunctor to a product with given components. -/
abbrev pairing {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
    {C : Type u₃} [Bicategory.{w₃, v₃} C] (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) : A ⥤ᵖ B × C :=
  (diag A).toPseudofunctor.comp (F.prod G)

section Product

variable {A : Bicat.{w, v, u}}

/-- The property of a product depends on each pseudofunctor with its target. -/
theorem isProduct_congr {ι : Type} {B B' : ι → Bicat.{w, v, u}} {F : ∀ i, A ⥤ᵖ B i}
    {F' : ∀ i, A ⥤ᵖ B' i} (h : IsProduct F)
    (e : ∀ i, (⟨B i, F i⟩ : Σ B : Bicat.{w, v, u}, A ⥤ᵖ B) = ⟨B' i, F' i⟩) : IsProduct F' := by
  have e' : (fun i => (⟨B i, F i⟩ : Σ B : Bicat.{w, v, u}, A ⥤ᵖ B)) = fun i => ⟨B' i, F' i⟩ :=
    funext e
  change IsProduct fun i => ((fun i => (⟨B i, F i⟩ : Σ B : Bicat.{w, v, u}, A ⥤ᵖ B)) i).2 at h
  rw [e'] at h
  exact h

/-- Two pseudofunctors that are together an equivalence with the product give a biequivalence. -/
theorem isBiequivalence_pairing₂ {B₀ B₁ : Bicat.{w, v, u}} {F₀ : A ⥤ᵖ B₀} {F₁ : A ⥤ᵖ B₁}
    (h : IsProduct (A := A) (B := fun i : Fin 2 => match i with | 0 => B₀ | 1 => B₁)
      fun i => match i with | 0 => F₀ | 1 => F₁) : (pairing F₀ F₁).IsBiequivalence := by
  refine ⟨fun b => ?_, fun X Y => ?_⟩
  · obtain ⟨a, ha⟩ := h.2 fun i => match i with | 0 => b.1 | 1 => b.2
    choose f g u c using ha
    exact ⟨a, ⟨.mkOfAdjointifyCounit (f := f 0 ×ₘ f 1) (g := g 0 ×ₘ g 1)
      (.prod (u 0).some (u 1).some) (.prod (c 0).some (c 1).some)⟩⟩
  · have hF := h.1 X Y
    exact {
      faithful := ⟨fun e => hF.faithful.map_injective <| funext fun i => match i with
        | 0 => congrArg (·.1) e
        | 1 => congrArg (·.2) e⟩
      full := ⟨fun m =>
        let ⟨η, hη⟩ := hF.full.map_surjective fun i => match i with | 0 => m.1 | 1 => m.2
        ⟨η, Prod.ext (congrFun hη 0) (congrFun hη 1)⟩⟩
      essSurj := ⟨fun y =>
        let ⟨f, ⟨e⟩⟩ := hF.essSurj.mem_essImage fun i => match i with | 0 => y.1 | 1 => y.2
        ⟨f, ⟨.prod (Pi.isoApp e 0) (Pi.isoApp e 1)⟩⟩⟩ }

/-- Three pseudofunctors that are together an equivalence with the product give a biequivalence. -/
theorem isBiequivalence_pairing₃ {B₀ B₁ B₂ : Bicat.{w, v, u}} {F₀ : A ⥤ᵖ B₀} {F₁ : A ⥤ᵖ B₁}
    {F₂ : A ⥤ᵖ B₂}
    (h : IsProduct (A := A) (B := fun i : Fin 3 => match i with | 0 => B₀ | 1 => B₁ | 2 => B₂)
      fun i => match i with | 0 => F₀ | 1 => F₁ | 2 => F₂) :
    (pairing (pairing F₀ F₁) F₂).IsBiequivalence := by
  refine ⟨fun b => ?_, fun X Y => ?_⟩
  · obtain ⟨a, ha⟩ := h.2 fun i => match i with | 0 => b.1.1 | 1 => b.1.2 | 2 => b.2
    choose f g u c using ha
    exact ⟨a, ⟨.mkOfAdjointifyCounit (f := (f 0 ×ₘ f 1) ×ₘ f 2) (g := (g 0 ×ₘ g 1) ×ₘ g 2)
      (.prod (.prod (u 0).some (u 1).some) (u 2).some)
      (.prod (.prod (c 0).some (c 1).some) (c 2).some)⟩⟩
  · have hF := h.1 X Y
    exact {
      faithful := ⟨fun e => hF.faithful.map_injective <| funext fun i => match i with
        | 0 => congrArg (·.1.1) e
        | 1 => congrArg (·.1.2) e
        | 2 => congrArg (·.2) e⟩
      full := ⟨fun m =>
        let ⟨η, hη⟩ := hF.full.map_surjective fun i => match i with
          | 0 => m.1.1 | 1 => m.1.2 | 2 => m.2
        ⟨η, Prod.ext (Prod.ext (congrFun hη 0) (congrFun hη 1)) (congrFun hη 2)⟩⟩
      essSurj := ⟨fun y =>
        let ⟨f, ⟨e⟩⟩ := hF.essSurj.mem_essImage fun i => match i with
          | 0 => y.1.1 | 1 => y.1.2 | 2 => y.2
        ⟨f, ⟨.prod (.prod (Pi.isoApp e 0) (Pi.isoApp e 1)) (Pi.isoApp e 2)⟩⟩⟩ }

/-- Four pseudofunctors that are together an equivalence with the product give a biequivalence. -/
theorem isBiequivalence_pairing₄ {B₀ B₁ B₂ B₃ : Bicat.{w, v, u}} {F₀ : A ⥤ᵖ B₀} {F₁ : A ⥤ᵖ B₁}
    {F₂ : A ⥤ᵖ B₂} {F₃ : A ⥤ᵖ B₃}
    (h : IsProduct (A := A)
      (B := fun i : Fin 4 => match i with | 0 => B₀ | 1 => B₁ | 2 => B₂ | 3 => B₃)
      fun i => match i with | 0 => F₀ | 1 => F₁ | 2 => F₂ | 3 => F₃) :
    (pairing (pairing (pairing F₀ F₁) F₂) F₃).IsBiequivalence := by
  refine ⟨fun b => ?_, fun X Y => ?_⟩
  · obtain ⟨a, ha⟩ := h.2 fun i => match i with
      | 0 => b.1.1.1 | 1 => b.1.1.2 | 2 => b.1.2 | 3 => b.2
    choose f g u c using ha
    exact ⟨a, ⟨.mkOfAdjointifyCounit (f := ((f 0 ×ₘ f 1) ×ₘ f 2) ×ₘ f 3)
      (g := ((g 0 ×ₘ g 1) ×ₘ g 2) ×ₘ g 3)
      (.prod (.prod (.prod (u 0).some (u 1).some) (u 2).some) (u 3).some)
      (.prod (.prod (.prod (c 0).some (c 1).some) (c 2).some) (c 3).some)⟩⟩
  · have hF := h.1 X Y
    exact {
      faithful := ⟨fun e => hF.faithful.map_injective <| funext fun i => match i with
        | 0 => congrArg (·.1.1.1) e
        | 1 => congrArg (·.1.1.2) e
        | 2 => congrArg (·.1.2) e
        | 3 => congrArg (·.2) e⟩
      full := ⟨fun m =>
        let ⟨η, hη⟩ := hF.full.map_surjective fun i => match i with
          | 0 => m.1.1.1 | 1 => m.1.1.2 | 2 => m.1.2 | 3 => m.2
        ⟨η, Prod.ext (Prod.ext (Prod.ext (congrFun hη 0) (congrFun hη 1)) (congrFun hη 2))
          (congrFun hη 3)⟩⟩
      essSurj := ⟨fun y =>
        let ⟨f, ⟨e⟩⟩ := hF.essSurj.mem_essImage fun i => match i with
          | 0 => y.1.1.1 | 1 => y.1.1.2 | 2 => y.1.2 | 3 => y.2
        ⟨f, ⟨.prod (.prod (.prod (Pi.isoApp e 0) (Pi.isoApp e 1)) (Pi.isoApp e 2))
          (Pi.isoApp e 3)⟩⟩⟩ }

end Product

variable {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u})

/-- The bicategory of arrows from `a` to `b`. -/
abbrev Arrow (a b : O) : Type u := D.obj (op (pair a b))

/-- The arrow from the vertex `i` to the vertex `j` of a string. -/
def arrow (s : LabelledSimplex O) (i j : Fin (s.len + 1))
    (ij : i ≤ j := by exact of_decide_eq_true rfl) :
    D.obj (op s) ⥤ᵖ Arrow D (s.vert i) (s.vert j) :=
  D.map (s.edge i j ij).op

/-- The two arrows of a string on three objects. -/
def legs₂ (a b c : O) : D.obj (op (triple a b c)) ⥤ᵖ Arrow D a b × Arrow D b c :=
  pairing (arrow D (triple a b c) 0 1) (arrow D (triple a b c) 1 2)

/-- The three arrows of a string on four objects. -/
def legs₃ (a b c d : O) :
    D.obj (op (quadruple a b c d)) ⥤ᵖ (Arrow D a b × Arrow D b c) × Arrow D c d :=
  pairing (pairing (arrow D (quadruple a b c d) 0 1) (arrow D (quadruple a b c d) 1 2))
    (arrow D (quadruple a b c d) 2 3)

/-- The four arrows of a string on five objects. -/
def legs₄ (a b c d e : O) : D.obj (op (quintuple a b c d e)) ⥤ᵖ
    ((Arrow D a b × Arrow D b c) × Arrow D c d) × Arrow D d e :=
  pairing (pairing (pairing (arrow D (quintuple a b c d e) 0 1)
    (arrow D (quintuple a b c d e) 1 2)) (arrow D (quintuple a b c d e) 2 3))
    (arrow D (quintuple a b c d e) 3 4)

variable {D}

/-- The Segal condition in terms of the edges between successive vertices. -/
theorem isProduct_arrow (hD : IsSegal D) (s : LabelledSimplex O) :
    IsProduct (A := D.obj (op s))
      (B := fun i : Fin s.len => D.obj (op (pair (s.vert i.castSucc) (s.vert i.succ))))
      fun i => arrow D s i.castSucc i.succ i.castSucc_le_succ := by
  have key (v : Fin 2 → O) (θ : Fin 2 →o Fin (s.len + 1)) (hv : s.vert ∘ θ = v)
      (e : (⟨1, v⟩ : LabelledSimplex O) ⟶ s) (he : e.1 = SimplexCategory.mkHom θ) :
      (⟨_, restrict D s θ⟩ : Σ B : Bicat.{w, v, u}, D.obj (op s) ⥤ᵖ B) =
        ⟨D.obj (op ⟨1, v⟩), D.map e.op⟩ := by
    subst hv
    obtain rfl : e = ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩ := Subtype.ext he
    rfl
  exact isProduct_congr (hD s) fun i =>
    key _ _ (funext fun k => by match k with | 0 => rfl | 1 => rfl) _ rfl

/-- A string on three objects is given by its two arrows, up to equivalence. -/
theorem isBiequivalence_legs₂ (hD : IsSegal D) (a b c : O) : (legs₂ D a b c).IsBiequivalence :=
  isBiequivalence_pairing₂ (isProduct_congr (isProduct_arrow hD (triple a b c))
    fun i => match i with | 0 => rfl | 1 => rfl)

/-- A string on four objects is given by its three arrows, up to equivalence. -/
theorem isBiequivalence_legs₃ (hD : IsSegal D) (a b c d : O) :
    (legs₃ D a b c d).IsBiequivalence :=
  isBiequivalence_pairing₃ (isProduct_congr (isProduct_arrow hD (quadruple a b c d))
    fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl)

/-- A string on five objects is given by its four arrows, up to equivalence. -/
theorem isBiequivalence_legs₄ (hD : IsSegal D) (a b c d e : O) :
    (legs₄ D a b c d e).IsBiequivalence :=
  isBiequivalence_pairing₄ (isProduct_congr (isProduct_arrow hD (quintuple a b c d e))
    fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl)

end StatementNotions.SegalTricategory
