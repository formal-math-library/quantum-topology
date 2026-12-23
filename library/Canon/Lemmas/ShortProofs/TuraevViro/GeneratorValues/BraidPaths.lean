/-
The arcs of the braiding as paths of edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidConfiguration
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ChainTurns

/-!
# Paths in the configuration of a braiding

In a decomposition whose edges are those of three circles and of the three arcs of the braiding,
subdivided, the first and last darts of the paths have the orders of the configuration at the three
marked points and each first dart leads along its path to the last one.  A chain of erasures that
keeps exactly these twelve darts then ends in the configuration with single edges.

## Main definitions

* `IsPathEnd`: a dart and the reverse of the last dart of its path.
* `IsBraidPaths`: the orders and the paths.

## Main results

* `IsBraidPaths.isBraidMap_of_chain`: the configuration at the end of such a chain.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

/-- From the other end of `x` the steps `flip ∘ rot` reach `y` before any other dart in `S`. -/
def IsPathEnd {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (S : List D) (x y : D) : Prop :=
  ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip x) = y ∧
    ∀ m < n, (⇑(M.flip * M.rot))^[m] (M.flip x) ∉ S

/-- The darts `S` are the first and last darts of the paths of three circles and three arcs, in
the orders of the arcs of the braiding. -/
structure IsBraidPaths {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (u e₀ e₁ e₂ u' l c₁ l' r c₂ c₀ r' : D) : Prop where
  rot_outer : M.rot u = e₀ ∧ M.rot e₀ = e₁ ∧ M.rot e₁ = e₂ ∧ M.rot e₂ = u' ∧ M.rot u' = u
  rot_left : M.rot l = c₁ ∧ M.rot c₁ = l' ∧ M.rot l' = l
  rot_right : M.rot r = c₂ ∧ M.rot c₂ = c₀ ∧ M.rot c₀ = r' ∧ M.rot r' = r
  nodup : [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'].Nodup
  circles : IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] u u' ∧
    IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] l l' ∧
    IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] r r'
  arcs : IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] e₀ c₀ ∧
    IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] e₁ c₁ ∧
    IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] e₂ c₂

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l₀ : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  {u e₀ e₁ e₂ u' l c₁ l' r c₂ c₀ r' : D}

/-- **The configuration at the end of a chain.** -/
theorem IsBraidPaths.isBraidMap_of_chain
    (h : IsBraidPaths M u e₀ e₁ e₂ u' l c₁ l' r c₂ c₀ r')
    (P : VertexChain k M o base Z M' o' base' Z' ι l₀ T)
    (hι : ∀ x, x ∈ Set.range ι ↔ x ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r']) :
    ∃ U X₀ X₁ X₂ Y Z₂ : D', ι U = u ∧ ι X₀ = e₀ ∧ ι X₁ = e₁ ∧ ι X₂ = e₂ ∧ ι Y = l ∧ ι Z₂ = r ∧
      (ι (M'.flip U) = u' ∧ ι (M'.flip X₀) = c₀ ∧ ι (M'.flip X₁) = c₁ ∧ ι (M'.flip X₂) = c₂ ∧
        ι (M'.flip Y) = l' ∧ ι (M'.flip Z₂) = r') ∧
      IsBraidMap M' U X₀ X₁ X₂ Y Z₂ := by
  have hinj := VertexChain.injective k P
  have hex : ∀ x ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'], ∃ z, ι z = x :=
    fun x hx => (hι x).2 hx
  obtain ⟨U, hu⟩ := hex u (by simp)
  obtain ⟨X₀, hX₀⟩ := hex e₀ (by simp)
  obtain ⟨X₁, hX₁⟩ := hex e₁ (by simp)
  obtain ⟨X₂, hX₂⟩ := hex e₂ (by simp)
  obtain ⟨Y, hY⟩ := hex l (by simp)
  obtain ⟨Z₂, hZ⟩ := hex r (by simp)
  have hflip : ∀ {a : D'} {x y : D}, ι a = x →
      IsPathEnd M [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] x y →
      y ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] → ι (M'.flip a) = y := by
    rintro a x y rfl ⟨n, hn, hm⟩ hy
    obtain ⟨b, rfl⟩ := hex y hy
    rw [P.flip_eq_of_path hn fun m hm' e => hm m hm' ((hι _).1 e)]
  obtain ⟨hc₁, hc₂, hc₃⟩ := h.circles
  obtain ⟨ha₁, ha₂, ha₃⟩ := h.arcs
  have fU := hflip hu hc₁ (by simp)
  have fY := hflip hY hc₂ (by simp)
  have fZ := hflip hZ hc₃ (by simp)
  have f₀ := hflip hX₀ ha₁ (by simp)
  have f₁ := hflip hX₁ ha₂ (by simp)
  have f₂ := hflip hX₂ ha₃ (by simp)
  have hrot : ∀ {a b : D'} {x y : D}, ι a = x → ι b = y → M.rot x = y → M'.rot a = b :=
    fun ha hb e => hinj ((VertexChain.rot_apply k P _).trans (by rw [ha, hb, e]))
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.rot_outer
  obtain ⟨h6, h7, h8⟩ := h.rot_left
  obtain ⟨h9, h10, h11, h12⟩ := h.rot_right
  have hmap : [U, X₀, X₁, X₂, M'.flip U, Y, M'.flip X₁, M'.flip Y, Z₂, M'.flip X₂, M'.flip X₀,
      M'.flip Z₂].map ι = [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] := by
    simp [hu, hX₀, hX₁, hX₂, hY, hZ, fU, fY, fZ, f₀, f₁, f₂]
  refine ⟨U, X₀, X₁, X₂, Y, Z₂, hu, hX₀, hX₁, hX₂, hY, hZ, ⟨fU, f₀, f₁, f₂, fY, fZ⟩,
    ⟨hrot hu hX₀ h1, hrot hX₀ hX₁ h2, hrot hX₁ hX₂ h3, hrot hX₂ fU h4, hrot fU hu h5⟩,
    ⟨hrot hY f₁ h6, hrot f₁ fY h7, hrot fY hY h8⟩,
    ⟨hrot hZ f₂ h9, hrot f₂ f₀ h10, hrot f₀ fZ h11, hrot fZ hZ h12⟩, ?_, fun d => ?_⟩
  · exact List.Nodup.of_map ι (by rw [hmap]; exact h.nodup)
  · exact (List.mem_map_of_injective hinj).1 (by rw [hmap]; exact (hι _).1 ⟨d, rfl⟩)

end ShortProofs.TuraevViroExtended
