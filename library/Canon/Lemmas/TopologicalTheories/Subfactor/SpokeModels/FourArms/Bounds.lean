import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.Tabulations
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupConnection
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.RotationBounds
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Graphs

/-!
# The bounds of the 4442 connection

The numbers of edges of the connection of the 4442 graphs and the rotation of its three long arms
give the bounds `FarTopology.Subfactor.RotationBounds` for `α ᾱ`, once a non-zero flat field takes
the rotation times the square of `α ᾱ` to this square.

## Main definitions

* `FarTopology.Subfactor.FourArms.row`: the numbers of edges.
* `FarTopology.Subfactor.FourArms.rotationInv`: the inverse rotation.

## Main results

* `FarTopology.Subfactor.FourArms.isConnected_graph`
* `FarTopology.Subfactor.FourArms.rotationBounds`
-/

open CategoryTheory MonoidalCategory Limits Module Subfactor SmallIndexSubfactors

universe v u

namespace FarTopology.Subfactor.FourArms

/-- The number of edges of the connection between two vertices. -/
noncomputable def row (a x : Fin 15) : ℕ :=
  (List.range 28).countP fun e => decide (connTable.ends e = (a.1, x.1))

/-- The numbers of vertical edges of the connection. -/
theorem count_conn (a : Fin upper.n) (x : Fin lower.n) :
    Connection.count conn a x = row a x := by
  have key : ∀ a x : Fin 15,
      Fintype.card {e : Fin 28 // connTable.ends e.1 = (a.1, x.1)} = row a x := by decide +kernel
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight fun e => ?_)) (key a x)
  rw [Prod.ext_iff]
  exact and_congr Fin.ext_iff Fin.ext_iff

/-- The inverse of `rotation`. -/
def rotationInv : upper.Automorphism where
  img := rotation.pre
  pre := rotation.img

/-- The table of `rotationInv` passes its test. -/
theorem rotationInv_check : rotationInv.check = true := by
  decide +kernel

/-- The graph is connected: each vertex is joined to the centre. -/
theorem isConnected_graph : graph.IsConnected := by
  suffices key : ∀ a : Fin 15, Relation.ReflTransGen graph.adj (12 : Fin 15) a from
    TwoDTwo.isConnected_of_reach (K := graph) (12 : Fin 15) key
  intro a
  have step : ∀ {v w : Fin 15}, Relation.ReflTransGen graph.adj (12 : Fin 15) v →
      (w.1 ∈ upperNb.get v.1) → Relation.ReflTransGen graph.adj (12 : Fin 15) w :=
    fun h hw => h.tail hw
  have h3 := step (w := 3) .refl (by decide +kernel)
  have h7 := step (w := 7) .refl (by decide +kernel)
  have h11 := step (w := 11) .refl (by decide +kernel)
  have h13 := step (w := 13) .refl (by decide +kernel)
  have h2 := step (w := 2) h3 (by decide +kernel)
  have h6 := step (w := 6) h7 (by decide +kernel)
  have h10 := step (w := 10) h11 (by decide +kernel)
  have h1 := step (w := 1) h2 (by decide +kernel)
  have h5 := step (w := 5) h6 (by decide +kernel)
  have h9 := step (w := 9) h10 (by decide +kernel)
  match a with
  | 0 => exact step h1 (by decide +kernel)
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact step h5 (by decide +kernel)
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact step h9 (by decide +kernel)
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact .refl
  | 13 => exact h13
  | 14 => exact step h13 (by decide +kernel)

/-- The eigenvalue of the graph. -/
theorem root_mul_root : upper.root (GoldenCell.coding 3) * upper.root (GoldenCell.coding 3) =
    3 + Real.sqrt 5 := by
  rw [GraphTable.root_mul_self upper_check]
  change (GoldenCell.value (GoldenCell.golden 2 2 : GoldenCell 3)).re = _
  simp only [GoldenCell.value, GoldenRoot.value, GoldenRoot.root_sq,
    show (0 : GoldenRoot) = ⟨0, 0, 0, 0⟩ from rfl]
  simp
  ring

/-- The eigenvalue is above one. -/
theorem one_lt_root : 1 < upper.root (GoldenCell.coding 3) := by
  have := GraphTable.root_pos upper_check
  have := root_mul_root
  nlinarith [Real.sqrt_nonneg 5]

/-- The unit meets `α ᾱ` at most once at the end of a long arm. -/
theorem unit_count_le :
    ∑ x, Connection.count (K := graph) (L := graph) (conn.comp conn.dual) (0 : Fin 15) x *
      Connection.count (K := graph) (L := graph) (Connection.one graph) (0 : Fin 15) x ≤ 1 := by
  have h : ∑ x : Fin 15, algebraCount row 0 x * (if (0 : Fin 15) = x then 1 else 0) ≤ 1 := by
    decide +kernel
  refine (Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) ?_ ?_).trans_le h
  · refine (Connection.count_comp _ _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
    exact congrArg₂ (· * ·) (count_conn (0 : Fin 15) y)
      ((Connection.count_dual _ _ _).trans (count_conn x y))
  · refine (Connection.count_ofAut _ _ _ _ _ _).trans ?_
    exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl

/-- The connection of the rotation, as an object of the category of connections. -/
noncomputable abbrev turn : ConnCat graph :=
  translation upper_check rotation_check

/-- The connection of the inverse rotation, as an object of the category of connections. -/
noncomputable abbrev turnInv : ConnCat graph :=
  translation upper_check rotationInv_check

/-- The rotation has the inverse rotation as inverse and as square. -/
theorem nonempty_turn_isos : Nonempty (turnInv ⊗ turn ≅ 𝟙_ (ConnCat graph)) ∧
    Nonempty (turn ⊗ turnInv ≅ 𝟙_ (ConnCat graph)) ∧ Nonempty (turn ⊗ turn ≅ turnInv) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [turn, turnInv, translation, GraphTable.Automorphism.conn]
    refine (nonempty_ofAut_tensor_ofAut_iso (K := graph) _ _ (Equiv.refl _) _ _ _ _ _ _
      (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl) ?_).map fun i => i ≪≫ Iso.refl _
    exact fun a => Fin.ext (GraphTable.Automorphism.of_check rotation_check a.2).2.2.2.1
  · dsimp only [turn, turnInv, translation, GraphTable.Automorphism.conn]
    refine (nonempty_ofAut_tensor_ofAut_iso (K := graph) _ _ (Equiv.refl _) _ _ _ _ _ _
      (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl) ?_).map fun i => i ≪≫ Iso.refl _
    exact fun a => Fin.ext (GraphTable.Automorphism.of_check rotation_check a.2).2.2.1
  · dsimp only [turn, turnInv, translation, GraphTable.Automorphism.conn]
    have key : ∀ a : Fin 15, rotation.img (rotation.img a.1) = rotationInv.img a.1 := by
      decide +kernel
    exact nonempty_ofAut_tensor_ofAut_iso _ _ _ _ _ _ _ _ _ _ _ _ fun a => Fin.ext (key a)

/-- A non-zero flat field from the translate of the square of `α ᾱ` to this square gives a
morphism. -/
theorem finrank_square_hom_ne_zero {K L : StringGraph} (hK : K.IsConnected) (α : Connection K L)
    (τ : ConnCat K) (h : ∃ x, x ∈ Connection.Flat
      (Connection.comp (K := K) (L := K) (M := K) τ
        ((α.comp α.dual).comp (α.comp α.dual)))
      ((α.comp α.dual).comp (α.comp α.dual)) ∧ x ≠ 0) :
    finrank ℂ (τ ⊗ (connSquare α ⊗ connSquare α) ⟶
      connSquare α ⊗ connSquare α) ≠ 0 := by
  obtain ⟨x, hx, h0⟩ := h
  have key : ∀ {X Y : ConnCat K}, (∃ f : X ⟶ Y, f ≠ 0) → finrank ℂ (X ⟶ Y) ≠ 0 :=
    fun {X Y} hf => by
      have := Connection.finite_hom hK X Y
      exact (Module.finrank_pos_iff_exists_ne_zero.2 hf).ne'
  exact key (Connection.exists_hom_ne_zero_of_mem_flat hK
    (τ ⊗ (connSquare α ⊗ connSquare α)) (connSquare α ⊗ connSquare α) hx h0)

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [HasBinaryBiproducts D]

omit [HasBinaryBiproducts D] in
/-- **The bounds, carried by a full faithful monoidal functor.** -/
theorem rotationBounds (Φ : ConnCat graph ⥤ D) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
    [Φ.Faithful] {G : D} (e : Φ.obj (connSquare conn) ≅ G)
    (h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ connSquare conn) = 1)
    (hfield : ∃ x, x ∈ Connection.Flat
      ((GraphTable.Automorphism.conn upper_check rotation_check).comp
        ((conn.comp conn.dual).comp (conn.comp conn.dual)))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0) :
    RotationBounds G (Φ.obj turn) (Φ.obj turnInv) := by
  have hG : ∀ a b : Fin 15,
      Connection.count (K := graph) (L := graph) (conn.comp conn.dual) a b =
        algebraCount row a b := fun a b => by
    refine (Connection.count_comp _ _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
    exact congrArg₂ (· * ·) (count_conn a x)
      ((Connection.count_dual _ _ _).trans (count_conn b x))
  have hS : ∀ a b : Fin 15, Connection.count (K := graph) (L := graph) turn a b =
      if rotation.img a.1 = b.1 then 1 else 0 := fun a b => by
    dsimp only [turn, translation, GraphTable.Automorphism.conn]
    refine (Connection.count_ofAut _ _ _ _ _ _).trans ?_
    exact @if_congr _ _ _ (_) (_) _ _ _ _ Fin.ext_iff rfl rfl
  have htensor : ∀ (γ δ : ConnCat graph) (a b : Fin 15),
      Connection.count (K := graph) (L := graph) (γ ⊗ δ : ConnCat graph) a b =
        ∑ x : Fin 15, Connection.count (K := graph) (L := graph) γ a x *
          Connection.count (K := graph) (L := graph) δ x b :=
    fun γ δ a b => Connection.count_comp (K := graph) (L := graph) (M := graph) γ δ a b
  have hle := fun (X Y : ConnCat graph) =>
    Connection.finrank_hom_le_sum_count isConnected_graph X Y (0 : Fin 15)
  have hGG : ∀ b : Fin 15, Connection.count (K := graph) (L := graph)
      (connSquare conn ⊗ connSquare conn : ConnCat graph) (0 : Fin 15) b =
        ∑ x : Fin 15, algebraCount row 0 x * algebraCount row x b := fun b =>
    (htensor _ _ 0 b).trans
      (Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (hG 0 x) (hG x b))
  have hSG : ∀ b : Fin 15, Connection.count (K := graph) (L := graph)
      (turn ⊗ connSquare conn : ConnCat graph) (0 : Fin 15) b =
        ∑ x : Fin 15, (if rotation.img (0 : Fin 15).1 = x.1 then 1 else 0) * algebraCount row x b :=
    fun b => (htensor _ _ 0 b).trans
      (Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (hS 0 x) (hG x b))
  have hGb : ∑ b : Fin 15, algebraCount row 0 b * algebraCount row 0 b ≤ 2 := by decide +kernel
  have hGGb : ∑ b : Fin 15, (∑ x : Fin 15, algebraCount row 0 x * algebraCount row x b) *
      (∑ x : Fin 15, algebraCount row 0 x * algebraCount row x b) ≤ 14 := by decide +kernel
  have hSb : ∑ b : Fin 15, algebraCount row 0 b *
      (if rotation.img (0 : Fin 15).1 = b.1 then 1 else 0) ≤ 0 := by decide +kernel
  have hSGb : ∑ b : Fin 15, algebraCount row 0 b * (∑ x : Fin 15,
      (if rotation.img (0 : Fin 15).1 = x.1 then 1 else 0) * algebraCount row x b) ≤ 0 := by
    decide +kernel
  have hSGGb : ∑ b : Fin 15, (∑ x : Fin 15, algebraCount row 0 x * algebraCount row x b) *
      (∑ x : Fin 15,
        (if rotation.img (0 : Fin 15).1 = x.1 then 1 else 0) * algebraCount row x b) ≤ 0 := by
    decide +kernel
  let u : Φ.obj (𝟙_ (ConnCat graph)) ≅ 𝟙_ D := (Functor.Monoidal.εIso Φ).symm
  have t : ∀ {d d' : ConnCat graph} {A B : D}, (Φ.obj d ≅ A) → (Φ.obj d' ≅ B) →
      (Φ.obj (d ⊗ d') ≅ A ⊗ B) := fun eA eB =>
    (Functor.Monoidal.μIso Φ _ _).symm ≪≫ MonoidalCategory.tensorIso eA eB
  let rs := Iso.refl (Φ.obj turn)
  let ri := Iso.refl (Φ.obj turnInv)
  obtain ⟨⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩ := nonempty_turn_isos
  refine ⟨⟨(t ri rs).symm ≪≫ Φ.mapIso i₁ ≪≫ u⟩, ⟨(t rs ri).symm ≪≫ Φ.mapIso i₂ ≪≫ u⟩,
    ⟨(t rs rs).symm ≪≫ Φ.mapIso i₃⟩, (finrank_hom_functor Φ u e).trans h1,
    (finrank_hom_functor Φ e e).trans_le ((hle _ _).trans ?_),
    (finrank_hom_functor Φ (t e e) (t e e)).trans_le ((hle _ _).trans ?_),
    (finrank_hom_functor Φ rs e).trans (Nat.eq_zero_of_le_zero ((hle _ _).trans ?_)),
    (finrank_hom_functor Φ (t rs e) e).trans (Nat.eq_zero_of_le_zero ((hle _ _).trans ?_)),
    (finrank_hom_functor Φ (t rs e) (t e e)).trans
      (Nat.eq_zero_of_le_zero ((hle _ _).trans ?_)),
    (finrank_hom_functor Φ (t rs (t e e)) (t e e)).trans_ne ?_⟩
  · exact (Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hG 0 b) (hG 0 b)).trans_le hGb
  · exact (Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hGG b) (hGG b)).trans_le hGGb
  · exact (Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hG 0 b) (hS 0 b)).trans_le hSb
  · exact (Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hG 0 b) (hSG b)).trans_le hSGb
  · exact (Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hGG b) (hSG b)).trans_le hSGGb
  · exact finrank_square_hom_ne_zero isConnected_graph conn
      (GraphTable.Automorphism.conn upper_check rotation_check) hfield

end FarTopology.Subfactor.FourArms
