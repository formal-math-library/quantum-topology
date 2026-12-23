import Canon.CategoryTheory.FiberedCategory.Stack
import Mathlib.CategoryTheory.Sites.Spaces

universe w

open CategoryTheory Limits TopologicalSpace Functor

namespace CategoryTheory.PointFamilyStack

variable (X : Type) [TopologicalSpace X]

/-- An object: an open `V` of `X` and a family of types indexed by the points of `X`, of which
only the members over points of `V` enter the arrows. -/
structure Obj where
  /-- The open over which the object lies. -/
  base : Opens X
  /-- The family of types. -/
  fam : X → Type

variable {X}

/-- An arrow `(V, E) ⟶ (V', E')`: the inclusion `V ≤ V'` and maps `E x → E' x` at the points
`x` of `V`. -/
@[ext]
structure Hom (a b : Obj X) where
  /-- The inclusion of the bases. -/
  le : a.base ≤ b.base
  /-- The maps at the points of the source base. -/
  map : ∀ x, x ∈ a.base → a.fam x → b.fam x

/-- Families over opens, with pointwise maps. -/
instance category : Category (Obj X) where
  Hom := Hom
  id a := ⟨le_rfl, fun _ _ e => e⟩
  comp f g := ⟨(Hom.le f).trans (Hom.le g),
    fun x hx e => Hom.map g x ((Hom.le f) hx) (Hom.map f x hx e)⟩

/-- Two arrows of families are equal when their maps agree. -/
@[ext]
theorem hom_ext {a b : Obj X} {f g : a ⟶ b}
    (h : ∀ x hx e, Hom.map f x hx e = Hom.map g x hx e) :
    f = g :=
  Hom.ext (funext fun x => funext fun hx => funext fun e => h x hx e)

/-- Components of a composite. -/
theorem map_comp {a b c : Obj X} (f : a ⟶ b) (g : b ⟶ c) (x : X) (hx : x ∈ a.base)
    (e : a.fam x) :
    Hom.map (f ≫ g) x hx e = Hom.map g x ((Hom.le f) hx) (Hom.map f x hx e) := rfl

/-- Components of an identity. -/
theorem map_id (a : Obj X) (x : X) (hx : x ∈ a.base) (e : a.fam x) :
    Hom.map (𝟙 a) x hx e = e := rfl

variable (X) in
/-- The projection to the opens of `X`. -/
def proj : Obj X ⥤ Opens X where
  obj a := a.base
  map f := homOfLE (Hom.le f)

/-- The projection sends an object to its open. -/
theorem proj_obj (a : Obj X) : (proj X).obj a = a.base := rfl

/-- Over a preorder every arrow with the right ends lies over every arrow. -/
theorem isHomLift_of_base {R S : Opens X} (f : R ⟶ S) {a b : Obj X} (φ : a ⟶ b)
    (ha : a.base = R) (hb : b.base = S) : (proj X).IsHomLift f φ :=
  IsHomLift.of_fac _ _ _ ha hb (Subsingleton.elim _ _)

/-- An arrow of families is *pointwise bijective* when its maps are. -/
def Bij {a b : Obj X} (φ : a ⟶ b) : Prop := ∀ x hx, Function.Bijective (Hom.map φ x hx)

/-- The inverse of a pointwise bijective arrow at a point. -/
noncomputable def Bij.inv {a b : Obj X} {φ : a ⟶ b} (h : Bij φ) (x : X) (hx : x ∈ a.base) :
    b.fam x → a.fam x :=
  Function.surjInv (h x hx).2

/-- The inverse of a pointwise bijective arrow is a right inverse. -/
theorem Bij.map_inv {a b : Obj X} {φ : a ⟶ b} (h : Bij φ) (x : X) (hx : x ∈ a.base)
    (e : b.fam x) : Hom.map φ x hx (h.inv x hx e) = e :=
  Function.surjInv_eq (h x hx).2 e

/-- The inverse of a pointwise bijective arrow is a left inverse. -/
theorem Bij.inv_map {a b : Obj X} {φ : a ⟶ b} (h : Bij φ) (x : X) (hx : x ∈ a.base)
    (e : a.fam x) : h.inv x hx (Hom.map φ x hx e) = e :=
  (h x hx).1 (Bij.map_inv h x hx _)

/-- A pointwise bijective arrow is strongly cartesian over every arrow with its ends. -/
theorem isStronglyCartesian_of_bij {R S : Opens X} (f : R ⟶ S) {a b : Obj X} (φ : a ⟶ b)
    (ha : a.base = R) (hb : b.base = S) (h : Bij φ) : (proj X).IsStronglyCartesian f φ where
  toIsHomLift := isHomLift_of_base f φ ha hb
  universal_property' {a'} g φ' _ := by
    refine ⟨⟨leOfHom g |>.trans ha.ge, fun x hx e => h.inv x ((leOfHom g |>.trans ha.ge) hx)
      (Hom.map φ' x hx e)⟩, ⟨isHomLift_of_base _ _ rfl ha, ?_⟩, ?_⟩
    · ext x hx e
      exact h.map_inv x _ _
    · rintro χ ⟨-, hχ⟩
      ext x hx e
      rw [← hχ]
      exact (h.inv_map x _ _).symm

/-- A cartesian arrow is pointwise bijective. -/
theorem bij_of_isCartesian {R S : Opens X} (f : R ⟶ S) {a b : Obj X} (φ : a ⟶ b)
    [(proj X).IsCartesian f φ] : Bij φ := by
  have ha := IsHomLift.domain_eq (proj X) f φ
  have hb := IsHomLift.codomain_eq (proj X) f φ
  let c : Obj X := ⟨a.base, b.fam⟩
  have hle : a.base ≤ b.base := Hom.le φ
  let ψ : c ⟶ b := ⟨hle, fun _ _ e => e⟩
  let r : a ⟶ c := ⟨le_rfl, fun x hx e => Hom.map φ x hx e⟩
  have : (proj X).IsHomLift f ψ := isHomLift_of_base _ _ ha hb
  have : (proj X).IsHomLift (𝟙 R) r := isHomLift_of_base _ _ ha ha
  let χ := IsCartesian.map (proj X) f φ ψ
  have hχ : χ ≫ φ = ψ := IsCartesian.fac (proj X) f φ ψ
  have : (proj X).IsHomLift (𝟙 R) (r ≫ χ) := isHomLift_of_base _ _ ha ha
  have hrχ : r ≫ χ = 𝟙 a := by
    rw [IsCartesian.map_uniq (proj X) f φ (φ' := φ) (r ≫ χ)
      (by rw [Category.assoc, hχ]; rfl),
      IsCartesian.map_self]
  intro x hx
  refine ⟨fun e e' hee => ?_, fun e => ⟨Hom.map χ x hx e, ?_⟩⟩
  · have h1 := congrArg (fun m : a ⟶ a => Hom.map m x hx e) hrχ
    have h2 := congrArg (fun m : a ⟶ a => Hom.map m x hx e') hrχ
    simp only [map_comp, map_id] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (Hom.map χ x hx) hee
  · have := congrArg (fun m : c ⟶ b => Hom.map m x hx e) hχ
    simpa only [map_comp] using this

/-- The arrow `(V, E) ⟶ (V', E)` with identity maps, for `V ≤ V'`. -/
def restrict (b : Obj X) {R : Opens X} (h : R ≤ b.base) : (⟨R, b.fam⟩ : Obj X) ⟶ b :=
  ⟨h, fun _ _ e => e⟩

/-- The families over opens form a fibred category: restriction is a cartesian lift. -/
theorem isFibered : (proj X).IsFibered :=
  IsFibered.of_exists_isStronglyCartesian fun b _ f =>
    ⟨_, restrict b (leOfHom f), isStronglyCartesian_of_bij f _ rfl rfl
      fun _ _ => Function.bijective_id⟩

section Descent

variable {D : Opens X} {ι : Type w} {U : ι → Opens X} {f : ∀ i, U i ⟶ D}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}

/-- A point of two members lies in their chosen overlap. -/
theorem mem_pullback {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) : x ∈ (sq i j).pullback :=
  leOfHom ((sq i j).isPullback.lift (homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
    (homOfLE inf_le_right) (Subsingleton.elim _ _)) ⟨hi, hj⟩

/-- A point of three members lies in their chosen triple overlap. -/
theorem mem_pullback₃ {i j k : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    x ∈ (sq₃ i j k).pullback := by
  obtain ⟨φ, -⟩ := (sq₃ i j k).exists_lift (homOfLE (inf_le_left.trans inf_le_left :
    U i ⊓ U j ⊓ U k ≤ U i)) (homOfLE (inf_le_left.trans inf_le_right))
    (homOfLE inf_le_right) (homOfLE ((inf_le_right : U i ⊓ U j ⊓ U k ≤ U k).trans (leOfHom (f k))))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact leOfHom φ ⟨⟨hi, hj⟩, hk⟩

/-- A point of an open covered by a family lies in some member. -/
theorem exists_mem_of_covering
    (hf : Sieve.ofArrows U f ∈ Opens.grothendieckTopology X D) {x : X} (hx : x ∈ D) :
    ∃ i, x ∈ U i := by
  obtain ⟨V, g, hg, hxV⟩ := hf x hx
  obtain ⟨i, a, -⟩ := (Sieve.mem_ofArrows_iff U f g).1 hg
  exact ⟨i, a.le hxV⟩

variable (Y : DescentData (proj X) sq sq₃)

/-- In a descent datum, `ξᵢ` lies over `Dᵢ`. -/
theorem base₁ (i : ι) : (Y.obj₁ i).base = U i := by
  have := Y.isCartesian_fst i i
  exact IsHomLift.codomain_eq (proj X) (sq i i).p₁ (Y.fst i i)

/-- In a descent datum, `ξᵢⱼ` lies over the chosen overlap `Dᵢⱼ`. -/
theorem base₂ (i j : ι) : (Y.obj₂ i j).base = (sq i j).pullback := by
  have := Y.isCartesian_fst i j
  exact IsHomLift.domain_eq (proj X) (sq i j).p₁ (Y.fst i j)

/-- In a descent datum, `ξᵢⱼₖ` lies over the chosen triple overlap `Dᵢⱼₖ`. -/
theorem base₃ (i j k : ι) : (Y.obj₃ i j k).base = (sq₃ i j k).pullback := by
  have := Y.isCartesian_p₁₂ i j k
  exact IsHomLift.domain_eq (proj X) (sq₃ i j k).p₁₂ (Y.p₁₂ i j k)

variable {Y}

/-- A point under `ξᵢ` and `ξⱼ` lies under `ξᵢⱼ`. -/
theorem mem₂ {i j : ι} {x : X} (hi : x ∈ (Y.obj₁ i).base) (hj : x ∈ (Y.obj₁ j).base) :
    x ∈ (Y.obj₂ i j).base := by
  rw [base₂]; rw [base₁] at hi hj; exact mem_pullback hi hj

/-- A point under `ξᵢ`, `ξⱼ` and `ξₖ` lies under `ξᵢⱼₖ`. -/
theorem mem₃ {i j k : ι} {x : X} (hi : x ∈ (Y.obj₁ i).base) (hj : x ∈ (Y.obj₁ j).base)
    (hk : x ∈ (Y.obj₁ k).base) : x ∈ (Y.obj₃ i j k).base := by
  rw [base₃]; rw [base₁] at hi hj hk; exact mem_pullback₃ hi hj hk

variable (Y)

/-- The arrows `ξᵢⱼ ⟶ ξᵢ` of a descent datum are pointwise bijective. -/
theorem bij_fst (i j : ι) : Bij (Y.fst i j) :=
  have := Y.isCartesian_fst i j; bij_of_isCartesian (sq i j).p₁ _
/-- The arrows `ξᵢⱼ ⟶ ξⱼ` of a descent datum are pointwise bijective. -/
theorem bij_snd (i j : ι) : Bij (Y.snd i j) :=
  have := Y.isCartesian_snd i j; bij_of_isCartesian (sq i j).p₂ _
/-- The arrows `ξᵢⱼₖ ⟶ ξᵢⱼ` of a descent datum are pointwise bijective. -/
theorem bij_p₁₂ (i j k : ι) : Bij (Y.p₁₂ i j k) :=
  have := Y.isCartesian_p₁₂ i j k; bij_of_isCartesian (sq₃ i j k).p₁₂ _
/-- The arrows `ξᵢⱼₖ ⟶ ξᵢₖ` of a descent datum are pointwise bijective. -/
theorem bij_p₁₃ (i j k : ι) : Bij (Y.p₁₃ i j k) :=
  have := Y.isCartesian_p₁₃ i j k; bij_of_isCartesian (sq₃ i j k).p₁₃ _

/-- The transition bijection `ξᵢ ⟶ ξⱼ` at a point of both members: `snd ∘ fst⁻¹`. -/
noncomputable def trans (i j : ι) (x : X) (hi : x ∈ (Y.obj₁ i).base)
    (hj : x ∈ (Y.obj₁ j).base) (e : (Y.obj₁ i).fam x) : (Y.obj₁ j).fam x :=
  Hom.map (Y.snd i j) x (mem₂ hi hj) ((bij_fst Y i j).inv x (mem₂ hi hj) e)

/-- The transition carries the image of `ξᵢⱼ ⟶ ξᵢ` to that of `ξᵢⱼ ⟶ ξⱼ`. -/
theorem trans_fst (i j : ι) (x : X) (hi : x ∈ (Y.obj₁ i).base) (hj : x ∈ (Y.obj₁ j).base)
    (u : (Y.obj₂ i j).fam x) :
    trans Y i j x hi hj (Hom.map (Y.fst i j) x (mem₂ hi hj) u) =
      Hom.map (Y.snd i j) x (mem₂ hi hj) u := by
  rw [trans, Bij.inv_map]

/-- The cocycle condition at a point: `t_jk ∘ t_ij = t_ik`. -/
theorem trans_trans (i j k : ι) (x : X) (hi : x ∈ (Y.obj₁ i).base)
    (hj : x ∈ (Y.obj₁ j).base) (hk : x ∈ (Y.obj₁ k).base) (e : (Y.obj₁ i).fam x) :
    trans Y j k x hj hk (trans Y i j x hi hj e) = trans Y i k x hi hk e := by
  have h₃ := mem₃ (Y := Y) hi hj hk
  obtain ⟨u, rfl⟩ := (bij_fst Y i j x (mem₂ hi hj)).2 e
  obtain ⟨w, rfl⟩ := (bij_p₁₂ Y i j k x h₃).2 u
  have c₁ := congrArg (fun m => Hom.map m x h₃ w) (Y.comm₁ i j k)
  have c₂ := congrArg (fun m => Hom.map m x h₃ w) (Y.comm₂ i j k)
  have c₃ := congrArg (fun m => Hom.map m x h₃ w) (Y.comm₃ i j k)
  simp only [map_comp] at c₁ c₂ c₃
  rw [trans_fst, c₂, trans_fst, c₁, trans_fst, c₃]

/-- The transition from a member to itself is the identity. -/
theorem trans_self (i : ι) (x : X) (hi : x ∈ (Y.obj₁ i).base) (e : (Y.obj₁ i).fam x) :
    trans Y i i x hi hi e = e := by
  have hinj : Function.Injective (trans Y i i x hi hi) := by
    intro a b h
    exact Function.injective_surjInv _ ((bij_snd Y i i x (mem₂ hi hi)).1 h)
  exact hinj (trans_trans Y i i i x hi hi hi e)

/-- The glued family over `D`: at a point `x` covered by some `ξᵢ`, the member of `ξᵢ` at `x`
for a chosen such `i`. -/
def gluedFam (x : X) : Type :=
  Σ' h : (∃ i, x ∈ (Y.obj₁ i).base), (Y.obj₁ h.choose).fam x

/-- The leg `ξᵢ ⟶ (D, glued family)`: the transition to the chosen member. -/
noncomputable def gluedLeg (i : ι) : Y.obj₁ i ⟶ (⟨D, gluedFam Y⟩ : Obj X) :=
  ⟨(base₁ Y i).le.trans (leOfHom (f i)), fun x hx e =>
    ⟨⟨i, hx⟩, trans Y i _ x hx (⟨i, hx⟩ : ∃ i, x ∈ (Y.obj₁ i).base).choose_spec e⟩⟩

/-- The legs into the glued family are pointwise bijective. -/
theorem bij_gluedLeg (i : ι) : Bij (gluedLeg Y i) := by
  intro x hx
  refine ⟨fun a b h => ?_, fun e => ?_⟩
  · have h' := eq_of_heq (PSigma.mk.inj h).2
    have ha := congrArg (trans Y _ i x (⟨i, hx⟩ : ∃ i, x ∈ (Y.obj₁ i).base).choose_spec hx) h'
    rwa [trans_trans, trans_trans, trans_self, trans_self] at ha
  · obtain ⟨h, e⟩ := e
    refine ⟨trans Y _ i x h.choose_spec hx e, ?_⟩
    show (⟨⟨i, hx⟩, _⟩ : gluedFam Y x) = ⟨h, e⟩
    congr 1
    exact (trans_trans Y _ i _ x _ _ _ e).trans (trans_self Y _ x _ e)

/-- The cube over a descent datum: apex `D` with the glued family, legs the transitions. -/
noncomputable def gluedCube : CartesianCube (proj X) sq sq₃ where
  toDescentData := Y
  apex := ⟨D, gluedFam Y⟩
  leg := gluedLeg Y
  apex_over := rfl
  isCartesian_leg i := isStronglyCartesian_of_bij (f i) _ (base₁ Y i) rfl (bij_gluedLeg Y i)
  comm₀ i j := hom_ext fun x hx u => by
    show (⟨_, _⟩ : gluedFam Y x) = ⟨_, _⟩
    congr 1
    rw [← trans_trans Y i j _ x (Hom.le (Y.fst i j) hx) (Hom.le (Y.snd i j) hx)]
    exact congrArg _ (trans_fst Y i j x _ _ u)

variable {Y}

/-- A point under the apex of a cube lies under some `ξᵢ`. -/
theorem mem_obj₁ (hf : Sieve.ofArrows U f ∈ Opens.grothendieckTopology X D)
    (A : CartesianCube (proj X) sq sq₃) {x : X} (hx : x ∈ A.apex.base) :
    ∃ i, x ∈ (A.obj₁ i).base := by
  have hD : A.apex.base = D := A.apex_over
  obtain ⟨i, hi⟩ := exists_mem_of_covering hf (hD ▸ hx)
  exact ⟨i, (base₁ A.toDescentData i).symm ▸ hi⟩

/-- The legs of a cube are pointwise bijective. -/
theorem bij_leg (A : CartesianCube (proj X) sq sq₃) (i : ι) : Bij (A.leg i) :=
  have := A.isCartesian_leg i; bij_of_isCartesian (f i) _

/-- The apex arrow over a morphism of descent data, through the legs at a chosen member. -/
noncomputable def fullApex (hf : Sieve.ofArrows U f ∈ Opens.grothendieckTopology X D)
    {A B : CartesianCube (proj X) sq sq₃} (m : A.toDescentData ⟶ B.toDescentData) :
    A.apex ⟶ B.apex :=
  ⟨(show A.apex.base = B.apex.base from A.apex_over.trans B.apex_over.symm).le, fun x hx e =>
    Hom.map (B.leg _) x (Hom.le (DescentData.Hom.hom₁ m _) (mem_obj₁ hf A hx).choose_spec)
      (Hom.map (DescentData.Hom.hom₁ m _) x (mem_obj₁ hf A hx).choose_spec
        ((bij_leg A _).inv x (mem_obj₁ hf A hx).choose_spec e))⟩

/-- The apex arrow built from a morphism of descent data commutes with the legs. -/
theorem fullApex_leg (hf : Sieve.ofArrows U f ∈ Opens.grothendieckTopology X D)
    {A B : CartesianCube (proj X) sq sq₃} (m : A.toDescentData ⟶ B.toDescentData) (j : ι) :
    DescentData.Hom.hom₁ m j ≫ B.leg j = A.leg j ≫ fullApex hf m := by
  refine hom_ext fun x hx e => ?_
  let c := (mem_obj₁ hf A (Hom.le (A.leg j) hx)).choose
  have hc : x ∈ (A.obj₁ c).base := (mem_obj₁ hf A (Hom.le (A.leg j) hx)).choose_spec
  have h₂ : x ∈ (A.obj₂ c j).base := mem₂ hc hx
  obtain ⟨u, rfl⟩ := (bij_snd A.toDescentData c j x h₂).2 e
  have a₀ := congrArg (fun g => Hom.map g x h₂ u) (A.comm₀ c j)
  have b₀ := congrArg (fun g => Hom.map g x (Hom.le (DescentData.Hom.hom₂ m c j) h₂)
    (Hom.map (DescentData.Hom.hom₂ m c j) x h₂ u)) (B.comm₀ c j)
  have m₁ := congrArg (fun g => Hom.map g x h₂ u) (DescentData.Hom.fst m c j)
  have m₂ := congrArg (fun g => Hom.map g x h₂ u) (DescentData.Hom.snd m c j)
  simp only [map_comp] at a₀ b₀ m₁ m₂
  show _ = Hom.map (B.leg c) x _ (Hom.map (DescentData.Hom.hom₁ m c) x hc
    ((bij_leg A c).inv x hc (Hom.map (A.leg j) x hx (Hom.map (A.snd c j) x h₂ u))))
  rw [map_comp, ← m₂, ← b₀, m₁, ← a₀, Bij.inv_map]

/-- Along an open cover, the forgetful functor from cube data to descent data of the families
over opens is an equivalence. -/
theorem isEquivalence_forget (hf : Sieve.ofArrows U f ∈ Opens.grothendieckTopology X D) :
    (CartesianCube.forget : CartesianCube (proj X) sq sq₃ ⥤ _).IsEquivalence where
  faithful := ⟨fun {A B} a b h => by
    refine CartesianCube.Hom.ext h (hom_ext fun x hx e => ?_)
    obtain ⟨i, hi⟩ := mem_obj₁ hf A hx
    obtain ⟨e', rfl⟩ := (bij_leg A i x hi).2 e
    have ha := congrArg (fun g => Hom.map g x hi e') (CartesianCube.Hom.leg a i)
    have hb := congrArg (fun g => Hom.map g x hi e') (CartesianCube.Hom.leg b i)
    have hab : CartesianCube.Hom.toHom a = CartesianCube.Hom.toHom b := h
    simp only [map_comp] at ha hb
    rw [hab] at ha
    exact ha.symm.trans hb⟩
  full := ⟨fun {A B} m => ⟨⟨m, fullApex hf m,
    isHomLift_of_base _ _ A.apex_over B.apex_over, fullApex_leg hf m⟩, rfl⟩⟩
  essSurj := ⟨fun Y => obj_mem_essImage _ (gluedCube Y)⟩

end Descent

section Examples

/-- The constant family `Bool` over an open `V`. -/
def boolObj (V : Opens X) : Obj X := ⟨V, fun _ => Bool⟩

/-- The automorphism of `boolObj V` over `𝟙 V` negating `Bool` at every point. -/
def boolSwap (V : Opens X) : boolObj V ⟶ boolObj V := ⟨le_rfl, fun _ _ => not⟩

/-- `boolSwap V` lies over the identity of `V`. -/
theorem proj_map_boolSwap (V : Opens X) : (proj X).map (boolSwap V) = 𝟙 V := rfl

/-- Over a nonempty open, `boolSwap V` is not the identity: the fibre is not discrete. -/
theorem boolSwap_ne_id {V : Opens X} {x : X} (hx : x ∈ V) : boolSwap V ≠ 𝟙 (boolObj V) :=
  fun h => Bool.not_ne_self true (congrArg (fun g : boolObj V ⟶ boolObj V => Hom.map g x hx true) h)

/-- `boolSwap V` is its own inverse. -/
theorem boolSwap_comp_self (V : Opens X) : boolSwap V ≫ boolSwap V = 𝟙 (boolObj V) :=
  hom_ext fun _ _ e => Bool.not_not e

/-- The projection is not faithful when `X` has a point. -/
theorem not_faithful_proj (x : X) : ¬ (proj X).Faithful := fun _ =>
  boolSwap_ne_id (V := ⊤) (x := x) trivial ((proj X).map_injective rfl)

/-- Gluing over two disjoint opens: the family over `V ⊔ W` that is `a` on `V` and `b` on `W`. -/
def disjointGlue (a b : Obj X) : Obj X :=
  ⟨a.base ⊔ b.base, fun x => (x ∈ a.base → a.fam x) × (x ∈ b.base → b.fam x)⟩

/-- No point lies in two disjoint opens. -/
theorem not_mem_of_disjoint {a b : Obj X} (h : a.base ⊓ b.base = ⊥) {x : X}
    (ha : x ∈ a.base) (hb : x ∈ b.base) : False := by
  have : x ∈ a.base ⊓ b.base := ⟨ha, hb⟩
  rw [h] at this
  exact this

/-- The inclusion of `a` into the family glued from `a` and `b` over disjoint opens. -/
def disjointGlueLeft (a b : Obj X) (h : a.base ⊓ b.base = ⊥) : a ⟶ disjointGlue a b :=
  ⟨le_sup_left, fun _ hx e => (fun _ => e, fun hb => (not_mem_of_disjoint h hx hb).elim)⟩

/-- The inclusion of `b` into the family glued from `a` and `b` over disjoint opens. -/
def disjointGlueRight (a b : Obj X) (h : a.base ⊓ b.base = ⊥) : b ⟶ disjointGlue a b :=
  ⟨le_sup_right, fun _ hx e => (fun ha => (not_mem_of_disjoint h ha hx).elim, fun _ => e)⟩

/-- Gluing over disjoint opens: `a` and `b` are pullbacks of the glued family along the
inclusions of their bases into `V ⊔ W`. -/
theorem disjointGlue_isStronglyCartesian (a b : Obj X) (h : a.base ⊓ b.base = ⊥) :
    (proj X).IsStronglyCartesian (homOfLE (le_sup_left : a.base ≤ a.base ⊔ b.base))
        (disjointGlueLeft a b h) ∧
      (proj X).IsStronglyCartesian (homOfLE (le_sup_right : b.base ≤ a.base ⊔ b.base))
        (disjointGlueRight a b h) := by
  refine ⟨isStronglyCartesian_of_bij _ _ rfl rfl fun x hx => ⟨fun e e' he => ?_, fun g => ?_⟩,
    isStronglyCartesian_of_bij _ _ rfl rfl fun x hx => ⟨fun e e' he => ?_, fun g => ?_⟩⟩
  · exact congrFun (congrArg _root_.Prod.fst he) hx
  · refine ⟨g.1 hx, Prod.ext rfl (funext fun hb => (not_mem_of_disjoint h hx hb).elim)⟩
  · exact congrFun (congrArg _root_.Prod.snd he) hx
  · refine ⟨g.2 hx, Prod.ext (funext fun ha => (not_mem_of_disjoint h ha hx).elim) rfl⟩

end Examples

section SwapDatum

/-- The intersection of two opens over a third, as a chosen pullback. -/
def opensSq {U V W : Opens X} (f : U ⟶ W) (g : V ⟶ W) : ChosenPullback f g where
  pullback := U ⊓ V
  p₁ := homOfLE inf_le_left
  p₂ := homOfLE inf_le_right
  condition := Subsingleton.elim _ _
  isLimit := PullbackCone.IsLimit.mk _ (fun s => homOfLE (le_inf (leOfHom s.fst) (leOfHom s.snd)))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)

/-- The iterated intersections of a family of opens, as chosen triple overlaps. -/
def opensSq₃ {ι : Type w} {D : Opens X} {U : ι → Opens X} (f : ∀ i, U i ⟶ D) (i j k : ι) :
    ChosenPullback₃ (opensSq (f i) (f j)) (opensSq (f j) (f k)) (opensSq (f i) (f k)) where
  chosenPullback := opensSq _ _
  l := ⟨homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)),
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  hp₁ := Subsingleton.elim _ _
  hp₃ := Subsingleton.elim _ _

variable {D : Opens X} {U : Bool → Opens X} {f : ∀ i, U i ⟶ D}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-- The map `e ↦ e xor i xor j` of `Bool`: the identity when `i = j`, negation otherwise. -/
def twist (i j : Bool) (e : Bool) : Bool := xor e (xor i j)

/-- `twist i j` is a bijection. -/
theorem twist_bijective (i j : Bool) : Function.Bijective (twist i j) :=
  Function.Involutive.bijective fun e => by cases e <;> cases i <;> cases j <;> rfl

/-- The arrow `boolObj R ⟶ boolObj S` for `R ≤ S` applying `twist i j` at every point. -/
def twistHom (i j : Bool) {R S : Opens X} (h : R ≤ S) : boolObj R ⟶ boolObj S :=
  ⟨h, fun _ _ => twist i j⟩

/-- `twistHom` is strongly cartesian over the inclusion. -/
theorem twistHom_isStronglyCartesian (i j : Bool) {R S : Opens X} (g : R ⟶ S) :
    (proj X).IsStronglyCartesian g (twistHom i j (leOfHom g)) :=
  isStronglyCartesian_of_bij g _ rfl rfl fun _ _ => twist_bijective i j

/-- The descent datum on a cover indexed by `Bool` whose members are all the constant family
`Bool`: the arrows `ξᵢⱼ ⟶ ξᵢ` are identities at every point, the arrows `ξᵢⱼ ⟶ ξⱼ` are the
identity for `i = j` and the negation for `i ≠ j`, so the transition from one member to the other
is the negation of `Bool`; the cocycle condition holds since `twist j k ∘ twist i j = twist i k`. -/
def swapData : DescentData (proj X) sq sq₃ where
  obj₁ i := boolObj (U i)
  obj₂ i j := boolObj (sq i j).pullback
  obj₃ i j k := boolObj (sq₃ i j k).pullback
  fst i j := twistHom i i (leOfHom (sq i j).p₁)
  snd i j := twistHom i j (leOfHom (sq i j).p₂)
  p₁₂ i j k := twistHom i i (leOfHom (sq₃ i j k).p₁₂)
  p₁₃ i j k := twistHom i i (leOfHom (sq₃ i j k).p₁₃)
  p₂₃ i j k := twistHom i j (leOfHom (sq₃ i j k).p₂₃)
  isCartesian_fst _ _ := twistHom_isStronglyCartesian _ _ _
  isCartesian_snd _ _ := twistHom_isStronglyCartesian _ _ _
  isCartesian_p₁₂ _ _ _ := twistHom_isStronglyCartesian _ _ _
  isCartesian_p₁₃ _ _ _ := twistHom_isStronglyCartesian _ _ _
  isCartesian_p₂₃ _ _ _ := twistHom_isStronglyCartesian _ _ _
  comm₁ i j k := hom_ext fun _ _ e => by cases e <;> cases i <;> cases j <;> cases k <;> rfl
  comm₂ i j k := hom_ext fun _ _ e => by cases e <;> cases i <;> cases j <;> cases k <;> rfl
  comm₃ i j k := hom_ext fun _ _ e => by cases e <;> cases i <;> cases j <;> cases k <;> rfl

/-- In `swapData`, the transition from the member `true` to the member `false` sends `true` to
`false` at every point of their overlap. -/
theorem trans_swapData {x : X} (h₁ : x ∈ ((swapData sq sq₃).obj₁ true).base)
    (h₂ : x ∈ ((swapData sq sq₃).obj₁ false).base) :
    trans (swapData sq sq₃) true false x h₁ h₂ true = false :=
  trans_fst (swapData sq sq₃) true false x h₁ h₂ true

end SwapDatum

end CategoryTheory.PointFamilyStack
